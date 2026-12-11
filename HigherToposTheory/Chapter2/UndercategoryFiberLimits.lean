module

public import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Strict undercategory fibers over colimits of diagram shapes

At the limit step of HTT Lemma 2.4.5.1 (April 9, 2017, printed p. 135,
PDF p. 153), the strict fiber for a union of diagram shapes is computed as
the limit of their strict fibers. The calculation holds for any small
colimit in the category of diagrams over the ambient simplicial set.
The restriction maps and the ambient comparison maps are the actual
Book maps. The homotopy invariance of inverse limits is a separate step.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- A probe of the strict fiber is a join extension with its two legs fixed. -/
def simplicialUndercategoryFiberHomEquiv {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (T : SSet.{u}) :
    (T ⟶ simplicialUndercategoryFiber p x) ≃
      { a : simplicialJoin K T ⟶ C //
        simplicialJoinInl K T ≫ a = p ∧
        simplicialJoinInr K T ≫ a = stdSimplex.isTerminalObj₀.from T ≫ x } := by
  let q := simplicialUndercategoryProjection p
  let e := simplicialUndercategoryHomEquiv p T
  refine
    { toFun := fun f ↦ ⟨(e (f ≫ pullback.fst q x)).val, (e _).property, ?_⟩
      invFun := fun a ↦ pullback.lift (e.symm ⟨a.val, a.property.1⟩)
        (stdSimplex.isTerminalObj₀.from T) ?_
      left_inv := ?_
      right_inv := ?_ }
  · rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (f ≫ pullback.snd q x)
        (stdSimplex.isTerminalObj₀.from T)]
  · rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact a.property.2
  · intro f
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Equiv.symm_apply_apply]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro a
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

private theorem simplicialUndercategoryFiberHomEquiv_restrict {K L C T : SSet.{u}} (p : K ⟶ C)
    {q : L ⟶ C} (k : L ⟶ K) (h : k ≫ p = q) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (z : T ⟶ simplicialUndercategoryFiber p x) :
    (simplicialUndercategoryFiberHomEquiv q x T
        (z ≫ simplicialUndercategoryFiberRestrictTo p k h x)).val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 T) ≫
        (simplicialUndercategoryFiberHomEquiv p x T z).val := by
  change (simplicialUndercategoryHomEquiv q T
    ((z ≫ simplicialUndercategoryFiberRestrictTo p k h x) ≫
      pullback.fst (simplicialUndercategoryProjection q) x)).val = _
  rw [Category.assoc]
  unfold simplicialUndercategoryFiberRestrictTo
  rw [simplicialUndercategoryFiberChange_fst, ← Category.assoc,
    simplicialUndercategoryHomEquiv_change, Category.comp_id]
  rfl

private theorem simplicialUndercategoryChange_id {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialUndercategoryChange p (𝟙 K) (𝟙 C) (r := p) (by simp) =
      𝟙 (simplicialUndercategory p) := by
  let W := simplicialUndercategory p
  apply (simplicialUndercategoryHomEquiv p W).injective
  apply Subtype.ext
  have h := simplicialUndercategoryHomEquiv_change p (𝟙 K) (𝟙 C) (r := p) (by simp) (𝟙 W)
  rw [Category.id_comp] at h
  refine h.trans ?_
  rw [show (𝟙 K ×ₘ 𝟙 W) = 𝟙 (K, W) from rfl,
    CategoryTheory.Functor.map_id simplicialJoinBifunctor (K, W),
    Category.id_comp, Category.comp_id]

/-- Restriction gives a contravariant functor from diagrams to their strict fibers at a vertex. -/
@[expose] def simplicialUndercategoryStrictFiberFunctor {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (Over C)ᵒᵖ ⥤ SSet.{u} where
  obj d := simplicialUndercategoryFiber d.unop.hom x
  map f := simplicialUndercategoryFiberRestrictTo _ f.unop.left (Over.w f.unop) x
  map_id d := by
    change simplicialUndercategoryFiberRestrictTo d.unop.hom (𝟙 d.unop.left) (Category.id_comp _) x = _
    unfold simplicialUndercategoryFiberRestrictTo
    apply pullback.hom_ext <;>
      simp only [simplicialUndercategoryFiberChange_fst, simplicialUndercategoryFiberChange_snd,
        simplicialUndercategoryChange_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    change simplicialUndercategoryFiberRestrictTo _ (g.unop.left ≫ f.unop.left) (Over.w (f ≫ g).unop) x = _
    unfold simplicialUndercategoryFiberRestrictTo
    rw [simplicialUndercategoryFiberChange_comp]
    simp only [Category.id_comp]


/-- The actual strict fibers of a colimit diagram form a limit of the restrictions. -/
def isLimit_simplicialUndercategoryStrictFiberFunctor_of_isColimit
    {J : Type u} [Category.{u} J] {C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) {F : J ⥤ Over C} {c : Cocone F} (hc : IsColimit c) :
    IsLimit ((simplicialUndercategoryStrictFiberFunctor x).mapCone c.op) := by
  apply IsLimit.ofExistsUnique
  intro z
  let W := z.pt
  let E := F ⋙ Over.forget C
  let R := simplicialJoinUnderRight W
  let w := stdSimplex.isTerminalObj₀.from W ≫ x
  let : PreservesColimitsOfShape J R := simplicialJoinUnderRight_preservesColimitsOfShape J W
  let hE := isColimitOfPreserves (Over.forget C) hc
  let hR := isColimitOfPreserves R hE
  let probes (j : J) : W ⟶ simplicialUndercategoryFiber (F.obj j).hom x := z.π.app (op j)
  let maps (j : J) := simplicialUndercategoryFiberHomEquiv (F.obj j).hom x W (probes j)
  let D : Cocone (E ⋙ R) := {
    pt := Under.mk w
    ι := {
      app := fun j => Under.homMk (maps j).val (maps j).property.2
      naturality := by
        intro i j f
        apply Under.UnderMorphism.ext
        change simplicialJoinBifunctor.map ((F.map f).left ×ₘ 𝟙 W) ≫ (maps j).val =
          (maps i).val ≫ 𝟙 C
        rw [Category.comp_id]
        have hz : probes j ≫
          simplicialUndercategoryFiberRestrictTo (F.obj j).hom (F.map f).left (Over.w (F.map f)) x =
            probes i := z.w f.op
        exact (simplicialUndercategoryFiberHomEquiv_restrict (F.obj j).hom (F.map f).left
          (Over.w (F.map f)) x (probes j)).symm.trans
            (congrArg (fun g => (simplicialUndercategoryFiberHomEquiv (F.obj i).hom x W g).val) hz) } }
  let cj (j : J) : F.obj j ⟶ c.pt := c.ι.app j
  let l : R.obj c.pt.left ⟶ Under.mk w := hR.desc D
  let m : simplicialJoin c.pt.left W ⟶ C := l.right
  have hl (j : J) : simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ l.right = (maps j).val :=
    congrArg Under.Hom.right (hR.fac D j)
  have hleft : simplicialJoinInl c.pt.left W ≫ l.right = c.pt.hom := by
    apply hE.hom_ext
    intro j
    change (cj j).left ≫ (simplicialJoinInl c.pt.left W ≫ m) = (cj j).left ≫ c.pt.hom
    have hnat : simplicialJoinInl (F.obj j).left W ≫
        simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) = (cj j).left ≫ simplicialJoinInl c.pt.left W :=
      simplicialJoinInl_naturality (cj j).left (𝟙 W)
    have hm : simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ m = (maps j).val := hl j
    rw [← Category.assoc, ← hnat, Category.assoc, hm]
    exact (maps j).property.1.trans (Over.w (cj j)).symm
  let v := (simplicialUndercategoryFiberHomEquiv c.pt.hom x W).symm ⟨l.right, hleft, Under.w l⟩
  have hv : (simplicialUndercategoryFiberHomEquiv c.pt.hom x W v).val = l.right :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have fac (j : J) :
      v ≫ simplicialUndercategoryFiberRestrictTo c.pt.hom (cj j).left (Over.w (cj j)) x = probes j := by
    apply (simplicialUndercategoryFiberHomEquiv (F.obj j).hom x W).injective
    apply Subtype.ext
    exact (simplicialUndercategoryFiberHomEquiv_restrict c.pt.hom (cj j).left (Over.w (cj j)) x v).trans
      ((congrArg (simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ ·) hv).trans (hl j))
  refine ⟨v, fun j => fac j.unop, ?_⟩
  intro v' hv'
  let v₀ : W ⟶ simplicialUndercategoryFiber c.pt.hom x := v'
  show v₀ = v
  apply (simplicialUndercategoryFiberHomEquiv c.pt.hom x W).injective
  apply Subtype.ext
  rw [hv]
  let a := simplicialUndercategoryFiberHomEquiv c.pt.hom x W v₀
  let b : R.obj c.pt.left ⟶ Under.mk w := Under.homMk a.val a.property.2
  have ef : b = l := by
    apply hR.hom_ext
    intro j
    apply Under.UnderMorphism.ext
    change simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ a.val =
      simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ l.right
    have hz :
        v₀ ≫ simplicialUndercategoryFiberRestrictTo c.pt.hom (cj j).left (Over.w (cj j)) x =
          probes j := hv' (op j)
    exact ((simplicialUndercategoryFiberHomEquiv_restrict c.pt.hom (cj j).left (Over.w (cj j)) x v₀).symm.trans
      (congrArg (fun g => (simplicialUndercategoryFiberHomEquiv (F.obj j).hom x W g).val) hz)).trans
        (hl j).symm
  exact congrArg Under.Hom.right ef

/-- Changing the ambient simplicial set acts naturally on the strict-fiber functor. -/
@[expose] def simplicialUndercategoryStrictFiberFunctorPostcomp {C D : SSet.{u}}
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryStrictFiberFunctor x ⟶
      (Over.map q).op ⋙ simplicialUndercategoryStrictFiberFunctor (x ≫ q) where
  app d := simplicialUndercategoryFiberPostcomp d.unop.hom q x
  naturality {_ _} f :=
    simplicialUndercategoryFiberRestrictTo_postcomp _ f.unop.left (Over.w f.unop) q x


/-- Ambient change commutes with each strict comparison induced by a colimit leg. -/
theorem simplicialUndercategoryStrictFiberFunctorPostcomp_cocone_leg
    {J : Type u} [Category.{u} J] {C D : SSet.{u}}
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) {F : J ⥤ Over C} (c : Cocone F) (j : J) :
    simplicialUndercategoryFiberPostcomp c.pt.hom q x ≫
        ((simplicialUndercategoryStrictFiberFunctor (x ≫ q)).mapCone
          ((Over.map q).mapCocone c).op).π.app (op j) =
      ((simplicialUndercategoryStrictFiberFunctor x).mapCone c.op).π.app (op j) ≫
        simplicialUndercategoryFiberPostcomp (F.obj j).hom q x := by
  exact ((simplicialUndercategoryStrictFiberFunctorPostcomp q x).naturality (c.ι.app j).op).symm

end

end HigherToposTheory
