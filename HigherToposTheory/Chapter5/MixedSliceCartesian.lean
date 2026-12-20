module

public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter2.CartesianEdges
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.SliceEquivalences
import LeanFormalizations.Quasicategories.IteratedOvercategoryRelative
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Cartesian edges and final vertices of the mixed source slice

HTT Lemma 5.2.4.1 (April 2017, printed p. 350,
[PDF p. 368](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=368)).
For an edge over the forward arrow of the interval, its cone vertex
in the overcategory lies in the strict source slice. We compare the
actual projection of its iterated overcategory with the relative
Cartesian-edge comparison.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (leftJoinExtensions leftJoinExtensionsProjection
  leftJoinExtensionsPostcomp leftJoinExtensionsRestrict IsFinal overcategoryConeDiagram iteratedOvercategoryIso)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.MixedSliceCartesian

noncomputable section

private abbrev P : SSet.{u} := Δ[0]
private abbrev I : SSet.{u} := Δ[1]
private abbrev zero : P.{u} ⟶ I.{u} := stdSimplex.δ 1
private abbrev zpoint : I.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private theorem mono_bookOvercategoryProjection {K : SSet.{u}} (r : K ⟶ I.{u}) :
    Mono (simplicialOvercategoryProjection r) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro a b hab
  apply SSet.yonedaEquiv.symm.injective
  let F := simplicialOvercategoryHomEquiv r (stdSimplex.obj d.unop)
  apply F.injective
  apply Subtype.ext
  let f := F (SSet.yonedaEquiv.symm a)
  let g := F (SSet.yonedaEquiv.symm b)
  have hfree : simplicialJoinInl _ _ ≫ f.val = simplicialJoinInl _ _ ≫ g.val := by
    rw [← simplicialOvercategoryProjection_homEquiv r, ← simplicialOvercategoryProjection_homEquiv r]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hab
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro v
  rcases simplicialJoin_vertex_mem_range (stdSimplex.obj d.unop) K v with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hfree (op ⦋0⦌)) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.property.trans g.property.symm) (op ⦋0⦌)) y

private theorem mono_sharedOvercategoryProjection {K : SSet.{u}} (r : K ⟶ I.{u}) :
    Mono (leftJoinExtensionsProjection r) := by
  let : Mono (simplicialOvercategoryProjection r) := mono_bookOvercategoryProjection r
  have h : (simplicialOvercategoryIsoShared r).inv ≫ simplicialOvercategoryProjection r =
      leftJoinExtensionsProjection r := by
    rw [← simplicialOvercategoryIsoShared_projection r, Iso.inv_hom_id_assoc]
  rw [← h]
  infer_instance

private theorem bookOverEdge_projection :
    simplicialOvercategoryProjection (𝟙 I.{u}) = SSet.const zpoint := by
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro x
  let v := SSet.yonedaEquiv.symm x ≫ simplicialOvercategoryProjection (𝟙 I.{u})
  let s := pullback.lift (SSet.yonedaEquiv.symm x) (𝟙 P.{u}) (Category.id_comp v).symm
  have h := le_of_simplicialOvercategoryFiber_stdSimplex (𝟙 I.{u}) v (SSet.yonedaEquiv s)
  have hz : SSet.yonedaEquiv v = zpoint := by
    apply stdSimplex.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change SSet.yonedaEquiv v 0 = 0
    exact le_antisymm h (Fin.zero_le _)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hz
  exact hz

private def bookOverEdgeTerminal : IsTerminal (simplicialOvercategory (𝟙 I.{u})) := by
  let a := simplicialOvercategoryProjection (𝟙 I.{u})
  let h : 𝟙 (simplicialOvercategory (𝟙 I.{u})) ≫ a =
      stdSimplex.isTerminalObj₀.from _ ≫ zero := by
    dsimp only [a]
    rw [Category.id_comp, bookOverEdge_projection, zero, stdSimplex.δ_one_eq_const, SSet.comp_const]
  let e : simplicialOvercategory (𝟙 I.{u}) ≅ pullback a zero :=
    { hom := pullback.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) h
      inv := pullback.fst _ _
      hom_inv_id := pullback.lift_fst _ _ _
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  exact (isTerminalSimplicialOvercategoryFiberStdSimplex (𝟙 I.{u}) zero (by decide)).ofIso e.symm

private def sharedOverEdgeTerminal : IsTerminal (leftJoinExtensions (𝟙 I.{u})) :=
  bookOverEdgeTerminal.ofIso (simplicialOvercategoryIsoShared (𝟙 I.{u}))

open LeanFormalizations.Quasicategories (leftJoinExtensionsSimplexEquiv isIso_leftJoinExtensionsRestrict)

private abbrev joinStdIso (n : ℕ) := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 0

private theorem joinMap_zero_of_endpoint {n : ℕ}
    (f : LeanFormalizations.Quasicategories.simplicialJoin (Δ[n] : SSet.{u}) P ⟶ I)
    (h : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) P ≫ f = zero) :
    f = SSet.const zpoint := by
  let E := joinStdIso.{u} n
  let g := E.inv ≫ f
  let a := stdSimplex.fullyFaithful.preimage g
  have ha : stdSimplex.map a = g := stdSimplex.fullyFaithful.map_preimage g
  have hlast : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ g = zero := by
    dsimp only [g, E, joinStdIso]
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc, h]
  have hα : a.toOrderHom (Fin.last (n + 1)) = 0 := by
    rw [← ha, ← Functor.map_comp] at hlast
    exact congrArg (fun k : P.{u} ⟶ I.{u} ↦ SSet.yonedaEquiv k (0 : Fin 1)) hlast
  have ha0 : a = SimplexCategory.const ⦋n + 1⦌ ⦋1⦌ 0 := by
    apply SimplexCategory.Hom.ext _ _
    apply OrderHom.ext
    funext j
    change a.toOrderHom j = 0
    exact le_antisymm ((a.toOrderHom.monotone (Fin.le_last j)).trans_eq hα) (Fin.zero_le _)
  apply (cancel_epi E.inv).1
  change g = E.inv ≫ SSet.const zpoint
  rw [← ha, ha0, SSet.comp_const]
  rfl

/-- The strict source restriction of the point overcategory of `y`. -/
abbrev sourceSlice {M : SSet.{u}} (p : M ⟶ Δ[1]) (y : Δ[0] ⟶ M) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection y ≫ p) (stdSimplex.δ (1 : Fin 2))

/-- The source restriction is the literal pullback of the actual source fiber
and the overcategory projection, over the original total simplicial set. -/
theorem isPullback_sourceSlice {M : SSet.{u}} (p : M ⟶ Δ[1]) (y : Δ[0] ⟶ M) :
    ∃ j : sourceSlice p y ⟶ pullback p (stdSimplex.δ (1 : Fin 2)),
      j ≫ pullback.fst p (stdSimplex.δ (1 : Fin 2)) = pullback.fst _ _ ≫ leftJoinExtensionsProjection y ∧
      IsPullback (pullback.fst _ _) j (leftJoinExtensionsProjection y) (pullback.fst p (stdSimplex.δ (1 : Fin 2))) := by
  let a := leftJoinExtensionsProjection y
  let b := a ≫ p
  let j := pullback.lift (pullback.fst b zero ≫ a) (pullback.snd b zero)
    (by rw [Category.assoc, pullback.condition])
  refine ⟨j, pullback.lift_fst _ _ _, ?_⟩
  have outer : IsPullback (pullback.fst b zero) (j ≫ pullback.snd p zero) b zero := by
    rw [pullback.lift_snd]
    exact IsPullback.of_hasPullback b zero
  exact outer.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p zero)

/-- The same source restriction is the literal pullback with the Book
point-overcategory; the comparison identifies both pullback projections. -/
def sourceSliceIsoMixedSlice {M : SSet.{u}} (p : M ⟶ Δ[1]) (y : Δ[0] ⟶ M) :
    sourceSlice p y ≅ pullback (simplicialOvercategoryProjection y)
      (pullback.fst p (stdSimplex.δ (1 : Fin 2))) := by
  let j := (isPullback_sourceSlice p y).choose
  let a := simplicialOvercategoryIsoShared y
  have h : IsPullback (pullback.fst _ _ ≫ a.inv) j (simplicialOvercategoryProjection y)
      (pullback.fst p (stdSimplex.δ (1 : Fin 2))) := by
    refine (isPullback_sourceSlice p y).choose_spec.2.of_iso
      (Iso.refl _) a.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp [j]) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← simplicialOvercategoryIsoShared_projection y,
      Iso.inv_hom_id_assoc]
  exact h.isoPullback

@[reassoc]
theorem sourceSliceIsoMixedSlice_hom_fst {M : SSet.{u}} (p : M ⟶ Δ[1]) (y : Δ[0] ⟶ M) :
    (sourceSliceIsoMixedSlice p y).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared y).inv := by
  unfold sourceSliceIsoMixedSlice
  exact IsPullback.isoPullback_hom_fst _

@[reassoc]
theorem sourceSliceIsoMixedSlice_hom_snd_fst {M : SSet.{u}} (p : M ⟶ Δ[1]) (y : Δ[0] ⟶ M) :
    (sourceSliceIsoMixedSlice p y).hom ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ leftJoinExtensionsProjection y := by
  unfold sourceSliceIsoMixedSlice
  rw [← Category.assoc, IsPullback.isoPullback_hom_snd]
  exact (isPullback_sourceSlice p y).choose_spec.1

/-- The actual target point of the edge. -/
abbrev edgeTarget {M : SSet.{u}} (e : Δ[1] ⟶ M) : Δ[0] ⟶ M := stdSimplex.δ (0 : Fin 2) ≫ e

private def coneVertex {M : SSet.{u}} (e : I ⟶ M) : (leftJoinExtensions (edgeTarget e)) _⦋0⦌ :=
  (leftJoinExtensionsSimplexEquiv (edgeTarget e) ⦋0⦌).symm
    ⟨(joinStdIso 0).hom ≫ e, by
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      rw [show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
      rfl⟩

private theorem coneVertex_projection {M : SSet.{u}} (e : I ⟶ M) :
    SSet.const (coneVertex e) ≫ leftJoinExtensionsProjection (edgeTarget e) = zero ≫ e := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl P P ≫
    ((joinStdIso 0).hom ≫ e)) = _
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  rw [show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
  rfl

/-- The point in the strict source slice represented by the given interval edge. -/
def edgeVertex {M : SSet.{u}} (p : M ⟶ Δ[1]) (e : Δ[1] ⟶ M) (he : e ≫ p = 𝟙 (Δ[1] : SSet.{u})) :
    (sourceSlice p (edgeTarget e)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const (coneVertex e)) (𝟙 P) (by
    rw [← Category.assoc, coneVertex_projection, Category.assoc, he, Category.comp_id, Category.id_comp]))

private theorem edgeVertex_inclusion {M : SSet.{u}} (p : M ⟶ I) (e : I ⟶ M) (he : e ≫ p = 𝟙 I) :
    (SSet.const (edgeVertex p e he) : P ⟶ _) ≫ pullback.fst _ _ = SSet.const (coneVertex e) := by
  rw [← SSet.yonedaEquiv_symm_zero, edgeVertex, Equiv.symm_apply_apply, pullback.lift_fst]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the corresponding point of the Book overcategory recovers the original edge. -/
theorem edgeVertex_evaluation {M : SSet.{u}} (p : M ⟶ Δ[1]) (e : Δ[1] ⟶ M)
    (he : e ≫ p = 𝟙 (Δ[1] : SSet.{u})) :
    (simplicialOvercategoryHomEquiv (edgeTarget e) Δ[0]
      (SSet.const (edgeVertex p e he) ≫ (sourceSliceIsoMixedSlice p (edgeTarget e)).hom ≫
        pullback.fst _ _)).val = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ e := by
  rw [sourceSliceIsoMixedSlice_hom_fst, ← Category.assoc, edgeVertex_inclusion,
    ← simplicialOvercategoryIsoShared_homEquiv]
  let adj := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P).homEquiv P
    (Under.mk (edgeTarget e))
  let v : P ⟶ leftJoinExtensions (edgeTarget e) := SSet.const (coneVertex e)
  let iso := simplicialOvercategoryIsoShared (edgeTarget e)
  change (adj.symm ((v ≫ iso.inv) ≫ iso.hom)).right = _
  have hcomp : (v ≫ iso.inv) ≫ iso.hom = v := by simp
  rw [hcomp]
  have h := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
    (adj.symm v) (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← prod_id,
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id, Category.id_comp] at h
  have hv : v.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P)) = coneVertex e := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const]
  exact h.symm.trans (congrArg (fun w : (leftJoinExtensions (edgeTarget e)) _⦋0⦌ ↦ w.right) hv)

-- Taking the overcategory of a vertex over zero is unaffected by restricting
-- its ambient simplicial set to the strict zero fiber.
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_overcategorySourceFiberPostcomp {S : SSet.{u}} (b : S ⟶ I)
    (t : (pullback b zero) _⦋0⦌) :
    IsIso (leftJoinExtensionsPostcomp (SSet.const t : P ⟶ pullback b zero) (pullback.fst b zero)) := by
  let j := pullback.fst b zero
  let v := (SSet.const t : P ⟶ pullback b zero) ≫ j
  let f := leftJoinExtensionsPostcomp (SSet.const t : P ⟶ pullback b zero) j
  have hApp (d : SimplexCategoryᵒᵖ) : IsIso (f.app d) := by
    apply (isIso_iff_bijective _).2
    constructor
    · intro a c h
      apply Under.UnderMorphism.ext
      apply pullback.hom_ext
      · exact congrArg Under.Hom.right h
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro a
      let r : LeanFormalizations.Quasicategories.simplicialJoin (stdSimplex.obj d.unop) P ⟶ S := a.right
      have ha : LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d.unop) P ≫ r = v := Under.w a
      have h0 : LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d.unop) P ≫ (r ≫ b) = zero := by
        rw [← Category.assoc, ha]
        dsimp only [v, j]
        rw [Category.assoc]
        change (SSet.const t : P ⟶ _) ≫ pullback.fst b zero ≫ b = _
        rw [pullback.condition, ← Category.assoc]
        rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const t ≫ pullback.snd b zero) (𝟙 P), Category.id_comp]
      have hc : r ≫ b = (stdSimplex.isTerminalObj₀.from _) ≫ zero := by
        obtain ⟨⟨n⟩⟩ := d
        rw [joinMap_zero_of_endpoint (r ≫ b) h0, zero, stdSimplex.δ_one_eq_const, SSet.comp_const]
      let r' := pullback.lift r (stdSimplex.isTerminalObj₀.from _) hc
      have hr' : LeanFormalizations.Quasicategories.simplicialJoinInr (stdSimplex.obj d.unop) P ≫ r' = SSet.const t := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ha]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      refine ⟨Under.homMk r' hr', ?_⟩
      apply Under.UnderMorphism.ext
      exact pullback.lift_fst _ _ _
  exact NatIso.isIso_of_isIso_app _

open LeanFormalizations.Quasicategories (leftJoinExtensionsRelativeProjection
  leftJoinExtensionsRelativeProjection_fst leftJoinExtensions_transport_projection
  overcategoryConeDiagram_postcomp isCartesianEdge_iff_rlp_iteratedRelativeProjection
  isFinal_iff_rlp_leftJoinExtensionsProjection)

private theorem projection_zero_of_point {S : SSet.{u}} (b : S ⟶ I) (s : P ⟶ S)
    (hs : s ≫ b = zero) : leftJoinExtensionsProjection s ≫ b = SSet.const zpoint := by
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro a
  let r : LeanFormalizations.Quasicategories.simplicialJoin P P ⟶ S := a.right
  have h : LeanFormalizations.Quasicategories.simplicialJoinInr P P ≫ (r ≫ b) = zero := by
    rw [← Category.assoc, show LeanFormalizations.Quasicategories.simplicialJoinInr P P ≫ r = s from Under.w a, hs]
  have hr := joinMap_zero_of_endpoint (r ≫ b) h
  change b.app (op ⦋0⦌) (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl P P ≫ r)) = zpoint
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hr, SSet.comp_const, SSet.yonedaEquiv_const]

private theorem isPullback_postcomp_mono {A B C D Z : SSet.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D} (h : IsPullback a b f g)
    (m : D ⟶ Z) [Mono m] : IsPullback a b (f ≫ m) (g ≫ m) := by
  have w : a ≫ f ≫ m = b ≫ g ≫ m := by rw [← Category.assoc, h.w, Category.assoc]
  let lift (s : PullbackCone (f ≫ m) (g ≫ m)) : s.pt ⟶ A :=
    h.lift s.fst s.snd ((cancel_mono m).1 (by simpa only [Category.assoc] using s.condition))
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w lift ?_ ?_ ?_)
  · intro s
    exact h.lift_fst _ _ _
  · intro s
    exact h.lift_snd _ _ _
  · intro s l h₁ h₂
    apply h.hom_ext
    · exact h₁.trans (h.lift_fst _ _ _).symm
    · exact h₂.trans (h.lift_snd _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The final-object criterion in the printed proof of HTT Lemma 5.2.4.1.
The edge over the forward base arrow is Cartesian exactly when its actual
cone vertex in the source-restricted slice at its target is final. -/
theorem isCartesianEdge_iff_isFinal_edgeVertex {M : SSet.{u}}
    (p : M ⟶ Δ[1]) (e : Δ[1] ⟶ M) (he : e ≫ p = 𝟙 (Δ[1] : SSet.{u})) :
    IsCartesianEdge p e ↔ IsFinal (sourceSlice p (edgeTarget e)) (edgeVertex p e he) := by
  let y := edgeTarget e
  let c := coneVertex e
  let q := leftJoinExtensionsPostcomp y p
  let b₀ := leftJoinExtensionsProjection (y ≫ p)
  let b := leftJoinExtensionsProjection y ≫ p
  let s := (SSet.const c : P ⟶ leftJoinExtensions y) ≫ q
  let j := pullback.fst b zero
  let t := edgeVertex p e he
  let c' := q.app (op ⦋0⦌) c
  let d := overcategoryConeDiagram (y ≫ p) c'
  let E := joinStdIso.{u} 0
  have hq : q ≫ b₀ = b := LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection y p
  have hs : s = SSet.const c' := SSet.const_comp c q
  have hc : overcategoryConeDiagram y c = E.hom ≫ e := by
    rw [LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right]
    rfl
  have hd : E.inv ≫ d = 𝟙 I := by
    change E.inv ≫ overcategoryConeDiagram (y ≫ p) c' = _
    rw [← overcategoryConeDiagram_postcomp y p c]
    rw [hc, ← Category.assoc E.inv (E.hom ≫ e) p, Iso.inv_hom_id_assoc, he]
  let : IsIso (leftJoinExtensionsRestrict E.inv d) := isIso_leftJoinExtensionsRestrict _ _
  let W := leftJoinExtensions s
  let baseIso : W ≅ leftJoinExtensions (𝟙 I) :=
    eqToIso (congrArg leftJoinExtensions hs) ≪≫ iteratedOvercategoryIso (y ≫ p) c' ≪≫
      asIso (leftJoinExtensionsRestrict E.inv d) ≪≫ eqToIso (congrArg leftJoinExtensions hd)
  have hW : IsTerminal W := sharedOverEdgeTerminal.ofIso baseIso.symm
  let wIso : W ≅ P := hW.uniqueUpToIso stdSimplex.isTerminalObj₀
  let r := leftJoinExtensionsProjection s
  have hsb : s ≫ b₀ = zero := by
    dsimp only [s]
    rw [Category.assoc, hq]
    dsimp only [b]
    rw [← Category.assoc, coneVertex_projection, Category.assoc, he, Category.comp_id]
  have hr : r ≫ b₀ = wIso.hom ≫ zero := by
    rw [projection_zero_of_point b₀ s hsb, zero, stdSimplex.δ_one_eq_const, SSet.comp_const]
  let : Mono b₀ := mono_sharedOvercategoryProjection (y ≫ p)
  let R := pullback q r
  have hPB := isPullback_postcomp_mono (IsPullback.of_hasPullback q r) b₀
  rw [hq, hr] at hPB
  have hPB' : IsPullback (pullback.fst q r) (pullback.snd q r ≫ wIso.hom) b zero :=
    hPB.of_iso (Iso.refl _) (Iso.refl _) wIso (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  let rIso : R ≅ sourceSlice p y := hPB'.isoPullback
  let jMap := leftJoinExtensionsPostcomp (SSet.const t : P ⟶ sourceSlice p y) j
  let : IsIso jMap := isIso_overcategorySourceFiberPostcomp b t
  have ht : (SSet.const t : P ⟶ sourceSlice p y) ≫ j = SSet.const c := edgeVertex_inclusion p e he
  let eIso : leftJoinExtensions (SSet.const t : P ⟶ sourceSlice p y) ≅ leftJoinExtensions (SSet.const c : P ⟶ _) :=
    asIso jMap ≪≫ eqToIso (congrArg leftJoinExtensions ht)
  let rel := leftJoinExtensionsRelativeProjection (SSet.const c : P ⟶ leftJoinExtensions y) q
  let finalProjection := leftJoinExtensionsProjection (SSet.const t : P ⟶ sourceSlice p y)
  have hcomm : eIso.hom ≫ rel ≫ rIso.hom = finalProjection := by
    apply (cancel_mono j).1
    rw [Category.assoc, Category.assoc, hPB'.isoPullback_hom_fst, leftJoinExtensionsRelativeProjection_fst]
    change jMap ≫ eqToHom (congrArg leftJoinExtensions ht) ≫
      leftJoinExtensionsProjection (SSet.const c : P ⟶ leftJoinExtensions y) = _
    rw [leftJoinExtensions_transport_projection ht]
    exact LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection _ _
  let arIso : Arrow.mk finalProjection ≅ Arrow.mk rel := Arrow.isoMk eIso rIso.symm (by
    apply (cancel_mono rIso.hom).1
    change (eIso.hom ≫ rel) ≫ rIso.hom = (finalProjection ≫ rIso.inv) ≫ rIso.hom
    rw [Category.assoc eIso.hom, Category.assoc finalProjection, Iso.inv_hom_id, Category.comp_id]
    exact hcomm)
  have hec : E.inv ≫ overcategoryConeDiagram y c = e := by
    rw [hc, Iso.inv_hom_id_assoc]
  calc
    IsCartesianEdge p e ↔ (monomorphisms SSet.{u}).rlp rel := by
      apply (isCartesianEdge_iff_shared p e).trans
      have h := LeanFormalizations.Quasicategories.isCartesianEdge_iff_rlp_iteratedRelativeProjection y p c
      rw [show (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram y c = e from hec] at h
      exact h
    _ ↔ (monomorphisms SSet.{u}).rlp finalProjection :=
      ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff arIso).symm
    _ ↔ IsFinal (sourceSlice p y) t := (isFinal_iff_rlp_leftJoinExtensionsProjection t).symm

end

end HigherToposTheory.MixedSliceCartesian
