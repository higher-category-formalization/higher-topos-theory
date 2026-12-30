module

import HigherToposTheory.Chapter3.RelativeNerveStraighteningFormula
import HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import all HigherToposTheory.Chapter3.RelativeNerveStraighteningFormula

/-!
# The straightening of `N([2])` is not the nerve of the poset of chains

[HTT Remark 3.2.5.10 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=216)
(April 9, 2017, printed p. 198).

For a partially ordered set `P` and `X = N(P)` over itself, the printed remark identifies the value
of `St_φ(Xᵒᵖ)` at `p` with the nerve of the poset of nonempty finite chains in `P` with largest
element `p`. This fails for `P = [2]` and `p = 2` (Hub #3639). The poset has the four elements
`{2}`, `{1, 2}`, `{0, 2}` and `{0, 1, 2}`. The functor `St_φ` is formed along the counit `φ` to the
ordinary category `[2]ᵒᵖ`. The chains `{0, 2}` and `{0, 1, 2}` are the composites of the edge from
`0` to the cone point with two paths from `2` to `0`. These paths have the same image in `[2]ᵒᵖ`,
so the two chains give the same vertex of the value.

* `not_injective_straighteningSimplexValue`: the map from chains to the value of straightening,
  taken at the identity simplex of `N([2])`, is not injective on vertices.
* `exists_vertexAt`: each vertex of the value comes from a vertex of `N([2])`, so there are at most
  three.
* `isEmpty_straighteningValue_iso_nerve_chains`: the value is not isomorphic to the nerve of the
  poset of chains, by any isomorphism. The same holds for the opposite of this nerve.

The map from chains to the value exists for every small category, and its composite with the
comparison `α_C(X)` sends a chain to its smallest element
(`RelativeNerve.straighteningSimplexValue_comparison`). So the formula for `α_C(X)` in the remark
is correct on chains, and it factors through the value of straightening.
-/

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open PartialOrder
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion)
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.Examples.RelativeNerveChainModelCounterexample

noncomputable section

section General

variable {C : Type} [SmallCategory C] (X : Over (nerve C)) {n : ℕ} (x : X.left _⦋n⦌)

private theorem homMap_eComp {A D : SmallSimplicialCategory.{0}}
    (f : A ⟶ D) {x y z : A} {a b c : D}
    (hx : f.obj x = a) (hy : f.obj y = b) (hz : f.obj z = c) :
    eComp SSet.{0} x y z ≫ homMap f hx hz =
      (homMap f hx hy ⊗ₘ homMap f hy hz) ≫ eComp SSet.{0} a b c := by
  subst a
  subst b
  subst c
  simpa only [homMap, eqToHom_refl, Category.comp_id] using f.map_comp x y z

private abbrev straightening : SimplicialPresheaf (OrdinaryOppositeBase C) :=
  ((coherentStraighteningFunctor (ordinaryOppositeAugmentation C)).obj
    ((overOpFunctor (nerve C)).obj X)).presheaf

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing a mixed path with a path between old vertices only acts through an arrow of the
discrete category `Cᵒᵖ`. -/
private theorem exists_value_comp (i j : Fin (n + 1)) (a : pt.{0} j.rev ⟶ pt i.rev)
    (b : pt.{0} i.rev ⟶ tip n) :
    ∃ u, (straighteningSimplexValue X x j).app (op ⦋0⦌) (ComposableArrows.mk₀ (a ≫ b)) =
      ((straightening X).action (op ((X.hom.app (op ⦋n⦌) x).obj j))
        (op ((X.hom.app (op ⦋n⦌) x).obj i))).app (op ⦋0⦌)
          ⟨u, (straighteningSimplexValue X x i).app (op ⦋0⦌) (ComposableArrows.mk₀ b)⟩ := by
  let P := ((overOpFunctor (nerve C)).obj X).hom
  let B := coherentRelativeConeBase P (ordinaryOppositeAugmentation C)
  let k := straighteningSimplexBase X x
  let s : cosimplicialThickening.{0}.obj ⦋n⦌ := ⟨⟨j.rev⟩⟩
  let t : cosimplicialThickening.{0}.obj ⦋n⦌ := ⟨⟨i.rev⟩⟩
  have hf : relativeConeOldInclusion n ≫ straighteningSimplexCone X x = k ≫ B := by
    rw [oldIncl_eq]
    exact straighteningSimplexCone_oldFace X x
  have hB : Function.Injective B.obj := by
    intro c d h
    have hc (c : OrdinaryOppositeBase C) := congrArg
      (fun f : OrdinaryOppositeBase C ⟶ asSCat (ordinaryOppositePresheaf (leftAdjointObj X)) ↦
        f.obj c) (classified X).property.1
    exact Option.some.inj ((hc c).symm.trans ((congrArg (classified X).val.obj h).trans (hc d)))
  have hs : k.obj s = op ((X.hom.app (op ⦋n⦌) x).obj j) :=
    hB ((congrArg (fun f : cosimplicialThickening.{0}.obj ⦋n⦌ ⟶ coherentRelativeCone P
      (ordinaryOppositeAugmentation C) ↦ f.obj s) hf).symm.trans
        (straighteningSimplexCone_obj_old X x j))
  have ht : k.obj t = op ((X.hom.app (op ⦋n⦌) x).obj i) :=
    hB ((congrArg (fun f : cosimplicialThickening.{0}.obj ⦋n⦌ ⟶ coherentRelativeCone P
      (ordinaryOppositeAugmentation C) ↦ f.obj t) hf).symm.trans
        (straighteningSimplexCone_obj_old X x i))
  have : IsIso ((relativeConeOldInclusion.{0} n).map s t) := relativeConeOldInclusion_full s t
  let a₀ := (inv ((relativeConeOldInclusion.{0} n).map s t)).app (op ⦋0⦌) (ComposableArrows.mk₀ a)
  have ha : ((relativeConeOldInclusion.{0} n).map s t).app (op ⦋0⦌) a₀ = ComposableArrows.mk₀ a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.inv_hom_id ((relativeConeOldInclusion.{0} n).map s t)) (op ⦋0⦌)) _
  refine ⟨(homMap k hs ht).app (op ⦋0⦌) a₀, ?_⟩
  have h₁ := (homMap_comp (F := relativeConeOldInclusion n) (G := straighteningSimplexCone X x)
    (H := k ≫ B) hf (a := s) (b := t) rfl rfl (straighteningSimplexCone_obj_old X x j)
      (straighteningSimplexCone_obj_old X x i) (congrArg B.obj hs) (congrArg B.obj ht)).trans
    (homMap_comp (F := k) (G := B) (H := k ≫ B) rfl hs ht rfl rfl _ _).symm
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) a₀
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (homMap_eComp (straighteningSimplexCone X x) (straighteningSimplexCone_obj_old X x j)
      (straighteningSimplexCone_obj_old X x i) (straighteningSimplexCone_obj_tip X x)) (op ⦋0⦌))
    ⟨ComposableArrows.mk₀ a, ComposableArrows.mk₀ b⟩
  have hab : (eComp SSet.{0} (pt.{0} j.rev) (pt i.rev) (tip n)).app (op ⦋0⦌)
      ⟨ComposableArrows.mk₀ a, ComposableArrows.mk₀ b⟩ = ComposableArrows.mk₀ (a ≫ b) :=
    nerve.ext_of_isThin (C := SimplicialThickening.Path (pt.{0} j.rev).as (tip n).as)
      (funext fun l ↦ by obtain rfl := Fin.fin_one_eq_zero l; rfl)
  have hv : (homMap (straighteningSimplexCone X x) (straighteningSimplexCone_obj_old X x j)
      (straighteningSimplexCone_obj_old X x i)).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
        (B.map _ _).app (op ⦋0⦌) ((homMap k hs ht).app (op ⦋0⦌) a₀) :=
    (congrArg ((homMap (straighteningSimplexCone X x) (straighteningSimplexCone_obj_old X x j)
      (straighteningSimplexCone_obj_old X x i)).app (op ⦋0⦌)) ha.symm).trans h₂
  have hact := ConcreteCategory.congr_hom (NatTrans.congr_app (enrichedHomPresheaf_action B
    (coherentRelativeConeApex P (ordinaryOppositeAugmentation C))
      (op ((X.hom.app (op ⦋n⦌) x).obj j)) (op ((X.hom.app (op ⦋n⦌) x).obj i))) (op ⦋0⦌))
    ⟨(homMap k hs ht).app (op ⦋0⦌) a₀,
      (straighteningSimplexValue X x i).app (op ⦋0⦌) (ComposableArrows.mk₀ b)⟩
  refine (congrArg ((straighteningSimplexValue X x j).app (op ⦋0⦌)) hab.symm).trans
    (h₃.trans (Eq.trans ?_ hact.symm))
  exact congrArg (fun v ↦ (eComp SSet.{0} _ _ _).app (op ⦋0⦌) ⟨v,
    (straighteningSimplexValue X x i).app (op ⦋0⦌) (ComposableArrows.mk₀ b)⟩) hv

/-- The cone on a restricted simplex. -/
private theorem cone_restrict {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    thickeningMap.{0} (SimplexCategory.rev.map a) ≫ straighteningSimplexCone X x =
      straighteningSimplexCone X (X.left.map a.op x) := by
  let P := ((overOpFunctor (nerve C)).obj X).hom
  let b := SimplexCategory.rev.map a
  have hσ : stdSimplex.map b ≫ oppositeSimplex X x = oppositeSimplex X (X.left.map a.op x) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
    refine (op_map X.left b.op (opObjEquiv.symm x)).trans ?_
    exact congrArg (fun t : ⦋m⦌ ⟶ ⦋n⦌ ↦ opObjEquiv.symm (X.left.map t.op x))
      (SimplexCategory.rev_map_rev_map a)
  have hn := coherentRealizationStdSimplexIso.{0}.inv.naturality
    (AugmentedSimplexCategory.tensorHomOf b (𝟙 ⦋0⦌))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ straighteningJoinedSimplex P
    (ordinaryOppositeAugmentation C) (oppositeSimplex X x)) hn).trans
      ((Category.assoc _ _ _).trans ?_))
  refine congrArg ((coherentRealizationStdSimplexIso.app ⦋m + 1⦌).inv ≫ ·) ?_
  exact (straighteningJoinedSimplex_restrict P (ordinaryOppositeAugmentation C) b _).trans
    (congrArg (straighteningJoinedSimplex P (ordinaryOppositeAugmentation C)) hσ)

end General

/-! ### Paths -/

/-- The path from an old vertex directly to the last vertex. -/
private def direct {n : ℕ} (m : Fin (n + 1)) : pt.{0} m ⟶ tip n where
  I := {ULift.up m.castSucc, ULift.up (Fin.last (n + 1))}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le := by
    rintro k (rfl | rfl)
    exacts [le_rfl, Fin.le_last _]
  le_right := by
    rintro k (rfl | rfl)
    exacts [Fin.le_last _, le_rfl]

private theorem exists_decomposition {n : ℕ} (k : Fin (n + 1)) (p : pt.{0} k ⟶ tip n) :
    ∃ (m : Fin (n + 1)) (a : pt.{0} k ⟶ pt m), p = a ≫ direct m := by
  let s := pathPrefix p
  let m := (s.finset.max' s.nonempty).down
  have hm : ULift.up m.castSucc ∈ p.I := (mem_prefix p m).1 (s.finset.max'_mem s.nonempty)
  have hle (t : Fin (n + 1)) (ht : ULift.up t.castSucc ∈ p.I) : t ≤ m :=
    s.finset.le_max' (ULift.up t) ((mem_prefix p t).2 ht)
  refine ⟨m, ⟨{t | t ∈ p.I ∧ t ≤ ULift.up m.castSucc}, ⟨p.left, p.left_le _ hm⟩, ⟨hm, le_rfl⟩,
    fun t ht ↦ p.left_le t ht.1, fun t ht ↦ ht.2⟩, ?_⟩
  apply SimplicialThickening.hom_ext
  rintro ⟨t⟩
  cases t using Fin.lastCases with
  | last => exact iff_of_true p.right (Or.inr (Or.inr rfl))
  | cast t =>
    constructor
    · intro ht
      exact Or.inl ⟨ht, Fin.castSucc_le_castSucc_iff.2 (hle t ht)⟩
    · rintro (ht | ht | ht)
      · exact ht.1
      · exact ht ▸ hm
      · exact absurd (congrArg ULift.down ht) (Fin.castSucc_ne_last t)

/-! ### The nerve of `[2]` -/

/-- The nerve of `[2]` over itself. -/
private abbrev X : Over (nerve (Fin 3)) := Over.mk (𝟙 (nerve (Fin 3)))

/-- The value at `2` of the straightening of the opposite of the nerve of `[2]`. -/
abbrev straighteningValue : SSet.{0} :=
  ((coherentStraighteningFunctor (ordinaryOppositeAugmentation (Fin 3))).obj
    ((overOpFunctor (nerve (Fin 3))).obj (Over.mk (𝟙 (nerve (Fin 3)))))).presheaf.value
      (op (2 : Fin 3))

/-- The poset of nonempty finite chains in `P` with largest element `p`, ordered by inclusion. -/
abbrev ChainsWithMaximum {P : Type} [PartialOrder P] (p : P) :=
  {s : NonemptyFiniteChains P // IsGreatest (s.finset : Set P) p}

/-- Homs of the discrete category on `[2]ᵒᵖ` have at most one simplex in each degree. -/
private theorem hom_ext_discrete {a b : OrdinaryOppositeBase (Fin 3)} {d : SimplexCategoryᵒᵖ}
    (u v : (a ⟶[SSet.{0}] b).obj d) : u = v :=
  Quiver.Hom.unop_inj (Subsingleton.elim (α := (show (Fin 3)ᵒᵖ from b).unop ⟶
    (show (Fin 3)ᵒᵖ from a).unop) _ _)

private def toTwo (c : OrdinaryOppositeBase (Fin 3)) :
    (@EnrichedCategory.Hom SSet.{0} _ _ (OrdinaryOppositeBase (Fin 3)) _
      (op (2 : Fin 3)) c) _⦋0⦌ :=
  (homOfLE (Fin.le_last (show (Fin 3)ᵒᵖ from c).unop) : (show (Fin 3)ᵒᵖ from c).unop ⟶ 2).op

/-- Push a vertex of a value forward to the value at `2`. -/
private def push (c : OrdinaryOppositeBase (Fin 3)) (z : ((straightening X).value c) _⦋0⦌) :
    straighteningValue _⦋0⦌ :=
  ((straightening X).action (op 2) c).app (op ⦋0⦌) ⟨toTwo c, z⟩

/-- The vertex of the value at `2` given by the vertex `c` of the nerve. -/
private def vertexAt (c : Fin 3) : straighteningValue _⦋0⦌ :=
  push (op c) ((straighteningSimplexValue X (n := 0) (ComposableArrows.mk₀ c) 0).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (direct 0)))

private theorem push_action (a b : OrdinaryOppositeBase (Fin 3)) (u : (a ⟶[SSet.{0}] b) _⦋0⦌)
    (z : ((straightening X).value b) _⦋0⦌) :
    push a (((straightening X).action a b).app (op ⦋0⦌) ⟨u, z⟩) = push b z := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((straightening X).action_comp (op 2) a b) (op ⦋0⦌)) ⟨toTwo a, u, z⟩
  refine h.symm.trans ?_
  change ((straightening X).action (op 2) b).app (op ⦋0⦌) ⟨_, z⟩ = _
  exact congrArg (fun v ↦ ((straightening X).action (op 2) b).app (op ⦋0⦌) ⟨v, z⟩)
    (hom_ext_discrete _ _)

private theorem homMap_path {A D : Type} [LinearOrder A] [LinearOrder D] (f : A →o D)
    {a b : SimplicialThickening A} {c d : SimplicialThickening D}
    (ha : (SimplicialThickening.functor f).obj a = c)
    (hb : (SimplicialThickening.functor f).obj b = d) (p : a ⟶ b) :
    ((show ComposableArrows (c ⟶ d) 0 from
      (homMap (A := EnrichedCat.of SSet.{0} (SimplicialThickening A))
        (B := EnrichedCat.of SSet.{0} (SimplicialThickening D))
          (SimplicialThickening.functor f) ha hb).app (op ⦋0⦌) (ComposableArrows.mk₀ p)).obj 0).I =
      f '' p.I := by
  subst c d
  rfl

/-- On the direct path, a value only depends on the vertex of the simplex. -/
private theorem push_value_direct {n : ℕ} (x : X.left _⦋n⦌) (i : Fin (n + 1)) :
    push (op ((show ComposableArrows (Fin 3) n from x).obj i))
        ((straighteningSimplexValue X x i).app (op ⦋0⦌) (ComposableArrows.mk₀ (direct i.rev))) =
      vertexAt ((show ComposableArrows (Fin 3) n from x).obj i) := by
  have hy (y : X.left _⦋0⦌) : push (op ((show ComposableArrows (Fin 3) 0 from y).obj 0))
      ((straighteningSimplexValue X y 0).app (op ⦋0⦌) (ComposableArrows.mk₀ (direct 0))) =
        vertexAt ((show ComposableArrows (Fin 3) 0 from y).obj 0) := by
    obtain ⟨c, rfl⟩ := ComposableArrows.mk₀_surjective y
    rfl
  let a : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let b := SimplexCategory.rev.map a
  have hb : b.toOrderHom 0 = i.rev := by
    simp [b, a, SimplexCategory.rev_map_apply]
  have hpt : (thickeningMap.{0} b).obj (pt 0) = pt i.rev :=
    (thickeningMap_pt b 0).trans (congrArg pt hb)
  have h := homMap_comp (F := thickeningMap.{0} b) (G := straighteningSimplexCone X x)
    (H := straighteningSimplexCone X (X.left.map a.op x)) (cone_restrict X x a)
    hpt (thickeningMap_tip b) (straighteningSimplexCone_obj_old X x i)
    (straighteningSimplexCone_obj_tip X x)
    (straighteningSimplexCone_obj_old X (X.left.map a.op x) 0)
    (straighteningSimplexCone_obj_tip X (X.left.map a.op x))
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (ComposableArrows.mk₀ (direct 0))
  have hd : (homMap (A := EnrichedCat.of SSet.{0} (Thickening.{0} 0))
      (B := EnrichedCat.of SSet.{0} (Thickening.{0} n)) (thickeningMap.{0} b) hpt
        (thickeningMap_tip b)).app (op ⦋0⦌) (ComposableArrows.mk₀ (direct 0)) =
      ComposableArrows.mk₀ (direct i.rev) := by
    refine nerve.ext_of_isThin (C := SimplicialThickening.Path (pt.{0} i.rev).as (tip n).as)
      (funext fun l ↦ ?_)
    obtain rfl := Fin.fin_one_eq_zero l
    apply SimplicialThickening.Path.ext
    refine (homMap_path _ hpt (thickeningMap_tip b) (direct 0)).trans ?_
    have h₀ : (coneMap b).toOrderHom (Fin.castSucc 0) = i.rev.castSucc :=
      (coneMap_castSucc b 0).trans (congrArg Fin.castSucc hb)
    refine (Set.image_pair _ _ _).trans ?_
    exact congrArg₂ (fun s t : Fin (n + 2) ↦ ({ULift.up s, ULift.up t} : Set _)) h₀
      (coneMap_last b)
  refine Eq.trans ?_ (hy (X.left.map a.op x))
  exact congrArg (push _) ((congrArg ((straighteningSimplexValue X x i).app (op ⦋0⦌)) hd).symm.trans
    h')

/-- Every value of a path is one of the three vertices `vertexAt c`. -/
private theorem push_value {n : ℕ} (x : X.left _⦋n⦌) (j : Fin (n + 1))
    (p : pt.{0} j.rev ⟶ tip n) :
    ∃ c, push (op ((show ComposableArrows (Fin 3) n from x).obj j))
      ((straighteningSimplexValue X x j).app (op ⦋0⦌) (ComposableArrows.mk₀ p)) = vertexAt c := by
  obtain ⟨m, a, rfl⟩ := exists_decomposition _ p
  obtain ⟨i, rfl⟩ : ∃ i, i.rev = m := ⟨m.rev, Fin.rev_rev m⟩
  obtain ⟨u, hu⟩ := exists_value_comp X x i j a (direct i.rev)
  exact ⟨_, (congrArg (push _) hu).trans ((push_action _ _ u _).trans (push_value_direct x i))⟩

/-! ### Maps determined by vertices -/

/-- The simplicial set whose simplices are the families of propositions on their vertices. -/
private def cosk : SSet.{0} where
  obj d := Fin (d.unop.len + 1) → Prop
  map a := ↾fun f ↦ f ∘ a.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

private def vertexOf {Y : SSet.{0}} {d : SimplexCategoryᵒᵖ} (z : Y.obj d)
    (l : Fin (d.unop.len + 1)) : Y _⦋0⦌ :=
  Y.map (SimplexCategory.const ⦋0⦌ d.unop l).op z

private def toCosk {Y : SSet.{0}} (f : Y _⦋0⦌ → Prop) : Y ⟶ cosk where
  app _ := ↾fun z l ↦ f (vertexOf z l)
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    intro z
    funext l
    refine congrArg f ?_
    change Y.map _ (Y.map a z) = Y.map _ z
    rw [← comp_apply, ← Functor.map_comp]
    rfl

private theorem toCosk_app {Y : SSet.{0}} (f : Y _⦋0⦌ → Prop) {d : SimplexCategoryᵒᵖ}
    (z : Y.obj d) : (toCosk f).app d z = fun l ↦ f (vertexOf z l) := rfl

private theorem toCosk_action {B : SmallSimplicialCategory.{0}} (P : SimplicialPresheaf B)
    (a b : B) (f : (P.value a) _⦋0⦌ → Prop) (g : (P.value b) _⦋0⦌ → Prop)
    (h : ∀ u z, f ((P.action a b).app (op ⦋0⦌) ⟨u, z⟩) = g z) :
    P.action a b ≫ toCosk f = SemiCartesianMonoidalCategory.snd _ _ ≫ toCosk g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro w
  funext l
  have hn := (P.action a b).naturality_apply (SimplexCategory.const ⦋0⦌ d.unop l).op w
  have hw := h (vertexOf w.1 l) (vertexOf w.2 l)
  have hn' : vertexOf ((P.action a b).app d w) l =
      (P.action a b).app (op ⦋0⦌) ⟨vertexOf w.1 l, vertexOf w.2 l⟩ := hn.symm
  have hz : f (vertexOf ((P.action a b).app d w) l) = g (vertexOf w.2 l) :=
    (congrArg f hn').trans hw
  exact (congrFun (toCosk_app f ((P.action a b).app d w)) l).trans
    (hz.trans (congrFun (toCosk_app g w.2) l).symm)

/-- A predicate on the vertices of the value at `2` gives a map from straightening to a constant
diagram. -/
private def detect (f : straighteningValue _⦋0⦌ → Prop) :
    (coherentStraighteningFunctor (ordinaryOppositeAugmentation (Fin 3))).obj
      ((overOpFunctor (nerve (Fin 3))).obj X) ⟶
        ⟨SimplicialPresheaf.const (OrdinaryOppositeBase (Fin 3)) cosk⟩ :=
  SimplicialPresheaf.Transformation.ofAction (P := straightening X)
    (fun c ↦ toCosk fun z ↦ f (push c z)) (fun a b ↦ by
      rw [SimplicialPresheaf.const_action]
      exact (toCosk_action (straightening X) a b _ _ fun u z ↦
        congrArg f (push_action a b u z)).trans
        (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm)

private theorem component_detect (f : straighteningValue _⦋0⦌ → Prop)
    (c : OrdinaryOppositeBase (Fin 3)) :
    SimplicialPresheafDiagram.component (detect f) c = toCosk fun z ↦ f (push c z) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ c

/-- The value of straightening at `2` has no other vertices. -/
theorem exists_vertexAt (z : straighteningValue _⦋0⦌) : ∃ c, z = vertexAt c := by
  let f (z : straighteningValue _⦋0⦌) : Prop := ∃ c, z = vertexAt c
  have h : detect f = detect fun _ ↦ True := by
    apply coherentStraightening_hom_ext
    intro n x i
    let c : OrdinaryOppositeBase (Fin 3) := op ((show ComposableArrows (Fin 3) n from x).obj i)
    refine (congrArg (straighteningSimplexValue X x i ≫ ·) (component_detect f c)).trans
      (Eq.trans ?_ (congrArg (straighteningSimplexValue X x i ≫ ·)
        (component_detect (fun _ ↦ True) c)).symm)
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro w
    funext l
    refine eq_true ?_
    let p : pt.{0} i.rev ⟶ tip n := (show ComposableArrows (pt.{0} i.rev ⟶ tip n) 0 from
      vertexOf w l).obj 0
    obtain ⟨c, hc⟩ := push_value x i p
    refine ⟨c, Eq.trans (congrArg (push _) ?_) hc⟩
    refine ((straighteningSimplexValue X x i).naturality_apply
      (SimplexCategory.const ⦋0⦌ d.unop l).op w).symm.trans ?_
    exact congrArg ((straighteningSimplexValue X x i).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  have h₂ := congrArg (fun k ↦ SimplicialPresheafDiagram.component k (op 2)) h
  have h₃ := (component_detect f (op 2)).symm.trans (h₂.trans (component_detect _ (op 2)))
  have h₄ := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋0⦌)) z) 0
  obtain ⟨c, hc⟩ := of_eq_true h₄
  refine ⟨c, Eq.trans ?_ hc⟩
  have hid : vertexOf z 0 = z := by
    have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
      ext t
      exact (Fin.fin_one_eq_zero t).symm ▸ rfl
    change straighteningValue.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [e]
    exact straighteningValue.map_id_apply (op ⦋0⦌) z
  have ht : toTwo (op 2) = (@eId SSet.{0} _ _ (OrdinaryOppositeBase (Fin 3)) _ (op 2)).app
      (op ⦋0⦌) PUnit.unit := hom_ext_discrete _ _
  have hp : push (op 2) z = z := by
    refine (congrArg (fun u ↦ ((straightening X).action (op 2) (op 2)).app (op ⦋0⦌) ⟨u, z⟩)
      ht).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((straightening X).action_id (op 2)) (op ⦋0⦌)) z
  exact hp.symm.trans (congrArg (push (op 2)) hid.symm)

/-! ### The two chains and the printed identification -/

/-- The identity simplex `0 ⟶ 1 ⟶ 2` of the nerve of `[2]`. -/
def identitySimplex : (nerve (Fin 3)) _⦋2⦌ := (𝟭 (Fin 3) : Fin 3 ⥤ Fin 3)

/-- The part in the old block of the path of the chain `{0, 1, 2}`. -/
private def fullOldPath : pt.{0} (n := 2) (2 : Fin 3).rev ⟶ pt (0 : Fin 3).rev where
  I := {t | t.down ≤ 2}
  left := show (0 : Fin 4) ≤ 2 by decide
  right := show (2 : Fin 4) ≤ 2 by decide
  left_le t _ := show (0 : Fin 4) ≤ t.down from Fin.zero_le _
  le_right _ ht := ht

/-- The part in the old block of the path of the chain `{0, 2}`. -/
private def skippingOldPath : pt.{0} (n := 2) (2 : Fin 3).rev ⟶ pt (0 : Fin 3).rev where
  I := {t | t.down = 0 ∨ t.down = 2}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le t _ := show (0 : Fin 4) ≤ t.down from Fin.zero_le _
  le_right t ht := show t.down ≤ (2 : Fin 4) by
    rcases ht with ht | ht <;> rw [ht]
    decide

/-- The chain `{0, 1, 2}` as a path from `2` to the added last vertex. In the reversed order it
visits every vertex. -/
def fullChain : pt.{0} (n := 2) (2 : Fin 3).rev ⟶ tip 2 := fullOldPath ≫ direct (0 : Fin 3).rev

/-- The chain `{0, 2}` as a path from `2` to the added last vertex. In the reversed order it skips
the vertex `1`. -/
def skippingChain : pt.{0} (n := 2) (2 : Fin 3).rev ⟶ tip 2 :=
  skippingOldPath ≫ direct (0 : Fin 3).rev

/-- The vertex `1` lies on the full chain. -/
theorem one_mem_fullChain : ULift.up (1 : Fin 3).rev ∈ (pathPrefix fullChain).finset :=
  (mem_prefix fullChain _).2 (Or.inl (show (1 : Fin 4) ≤ 2 by decide))

/-- The vertex `1` does not lie on the skipping chain. -/
theorem one_notMem_skippingChain :
    ULift.up (1 : Fin 3).rev ∉ (pathPrefix skippingChain).finset := by
  intro h
  rcases (mem_prefix skippingChain _).1 h with (h | h) | h | h
  · exact absurd (show (1 : Fin 4) = 0 from h) (by decide)
  · exact absurd (show (1 : Fin 4) = 2 from h) (by decide)
  · exact absurd (show (1 : Fin 4) = 2 from congrArg ULift.down h) (by decide)
  · exact absurd (show (1 : Fin 4) = 3 from congrArg ULift.down h) (by decide)

/-- The chains `{0, 1, 2}` and `{0, 2}` give the same vertex of the value of straightening at `2`:
both paths go through an arrow of the discrete category `[2]ᵒᵖ`. -/
theorem value_fullChain_eq_skippingChain :
    (straighteningSimplexValue (Over.mk (𝟙 (nerve (Fin 3)))) identitySimplex 2).app (op ⦋0⦌)
        (ComposableArrows.mk₀ fullChain) =
      (straighteningSimplexValue (Over.mk (𝟙 (nerve (Fin 3)))) identitySimplex 2).app (op ⦋0⦌)
        (ComposableArrows.mk₀ skippingChain) := by
  obtain ⟨u, hu⟩ := exists_value_comp X identitySimplex 0 2 fullOldPath (direct (0 : Fin 3).rev)
  obtain ⟨v, hv⟩ := exists_value_comp X identitySimplex 0 2 skippingOldPath
    (direct (0 : Fin 3).rev)
  obtain rfl := hom_ext_discrete u v
  exact hu.trans hv.symm

/-- The map from the chains of `[2]` with largest element `2` to the value of straightening is
not injective on vertices. -/
theorem not_injective_straighteningSimplexValue :
    ¬ Function.Injective
      ((straighteningSimplexValue (Over.mk (𝟙 (nerve (Fin 3)))) identitySimplex 2).app
        (op ⦋0⦌)) := by
  intro h
  have h' : fullChain = skippingChain := congrArg
    (fun z : ComposableArrows (pt.{0} (n := 2) (2 : Fin 3).rev ⟶ tip 2) 0 ↦ z.obj 0)
      (h value_fullChain_eq_skippingChain)
  exact one_notMem_skippingChain (h' ▸ one_mem_fullChain)

/-- A simplicial set with four different vertices is not isomorphic to the value at `2`. -/
private theorem isEmpty_iso {Y : SSet.{0}} (y : Bool × Bool → Y _⦋0⦌)
    (hy : Function.Injective y) : IsEmpty (straighteningValue ≅ Y) := by
  refine ⟨fun e ↦ ?_⟩
  have he (z : Y _⦋0⦌) : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) z
  choose c hc using fun b ↦ exists_vertexAt (e.inv.app (op ⦋0⦌) (y b))
  have h : Function.Injective c := fun a b hab ↦ hy (by
    rw [← he (y a), ← he (y b), hc a, hc b, hab])
  exact absurd (Fintype.card_le_of_injective c h) (by decide)

/-- The chain which contains `2`, and contains `0` and `1` as prescribed. -/
private def chainOf (b : Bool × Bool) : ChainsWithMaximum (2 : Fin 3) :=
  ⟨{ finset := {i | i = 2 ∨ i = 0 ∧ b.1 ∨ i = 1 ∧ b.2}
     nonempty := ⟨2, by simp⟩
     comparable := fun _ _ ↦ le_total _ _ }, by simp, fun i _ ↦ Fin.le_last i⟩

private theorem chainOf_injective : Function.Injective chainOf := by
  intro a b h
  have h' (i : Fin 3) := congrArg (fun s : ChainsWithMaximum (2 : Fin 3) ↦ i ∈ s.val.finset) h
  have h₀ := h' 0
  have h₁ := h' 1
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  simp [chainOf] at h₀ h₁
  simp [h₀, h₁]

/-- **The identification in HTT Remark 3.2.5.10 (3) fails for `P = [2]` at `p = 2`.** The value of
`St_φ(N(P)ᵒᵖ)` at `p` is not isomorphic to the nerve of the poset of nonempty finite chains in `P`
with largest element `p`. -/
theorem isEmpty_straighteningValue_iso_nerve_chains :
    IsEmpty (straighteningValue ≅ nerve (ChainsWithMaximum (2 : Fin 3))) :=
  isEmpty_iso (fun b ↦ ComposableArrows.mk₀ (chainOf b)) fun _ _ h ↦ chainOf_injective
    (congrArg (fun z : ComposableArrows (ChainsWithMaximum (2 : Fin 3)) 0 ↦ z.obj 0) h)

/-- The value is not isomorphic to the opposite of the nerve of the poset of chains either. -/
theorem isEmpty_straighteningValue_iso_nerve_chains_op :
    IsEmpty (straighteningValue ≅ (nerve (ChainsWithMaximum (2 : Fin 3))).op) :=
  isEmpty_iso (fun b ↦ opObjEquiv.symm (ComposableArrows.mk₀ (chainOf b))) fun _ _ h ↦
    chainOf_injective (congrArg (fun z : ComposableArrows (ChainsWithMaximum (2 : Fin 3)) 0 ↦
      z.obj 0) (opObjEquiv.symm.injective h))

end

end HigherToposTheory.Examples.RelativeNerveChainModelCounterexample
