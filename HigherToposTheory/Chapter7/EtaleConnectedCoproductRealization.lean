module

public import HigherToposTheory.Chapter7.EtaleSplitSchemeStages
import Mathlib.Topology.Connected.Clopen

/-!
# Realizing formal coproducts of connected étale charts

An actual map from a connected scheme to a coproduct lies in a unique clopen
summand. The open immersion of that summand recovers the scheme morphism.
Consequently an actual map between realized formal stages with connected
sources recovers the summand function and each original chart arrow.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace HigherToposTheory.EtaleSchemeComponents

universe u

private theorem schemeSummand_injective {T : Scheme.{u}} [Nonempty T] {I : Type u}
    (U : I → Scheme.{u}) :
    Function.Injective (fun p : Σ i, T ⟶ U i ↦ p.2 ≫ Sigma.ι U p.1) := by
  rintro ⟨i, f⟩ ⟨j, g⟩ h
  have hij : i = j := by
    by_contra hne
    exact (not_isEmpty_of_nonempty T) (isEmpty_of_commSq_sigmaι_of_ne ⟨h⟩ hne)
  subst j
  exact congrArg (Sigma.mk i) ((cancel_mono (Sigma.ι U i)).1 h)

private theorem schemeSummand_surjective {T : Scheme.{u}} [ConnectedSpace T] {I : Type u}
    (U : I → Scheme.{u}) :
    Function.Surjective (fun p : Σ i, T ⟶ U i ↦ p.2 ≫ Sigma.ι U p.1) := by
  intro f
  let e := sigmaMk U
  obtain ⟨i, g, _, hg⟩ := (e.symm.continuous.comp f.continuous).exists_lift_sigma
  have h : Set.range f ⊆ Set.range (Sigma.ι U i) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨g x, ?_⟩
    rw [← sigmaMk_mk]
    exact ((e.apply_symm_apply (f x)).symm.trans (congrArg e (congrFun hg x))).symm
  exact ⟨⟨i, IsOpenImmersion.lift (Sigma.ι U i) f h⟩, IsOpenImmersion.lift_fac _ _ _⟩

set_option backward.isDefEq.respectTransparency false in
/-- A map from a connected étale scheme to an actual coproduct uniquely selects a
summand and an arrow into it over the base. -/
def etaleSummandHomEquiv {X : Scheme.{u}} {T : X.Etale} [ConnectedSpace T.left]
    {I : Type u} (U : I → X.Etale) :
    (Σ i, T ⟶ U i) ≃ (T ⟶ ∐ U) := by
  let V := fun i ↦ (U i).left
  let e : (∐ U).left ≅ ∐ V := PreservesCoproduct.iso (underlying X) U
  have hι (i : I) : (Sigma.ι U i).left ≫ e.hom = Sigma.ι V i := by
    apply (cancel_mono e.inv).1
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    exact (ι_comp_sigmaComparison (underlying X) U i).symm
  refine Equiv.ofBijective (fun p ↦ p.2 ≫ Sigma.ι U p.1) ⟨?_, ?_⟩
  · rintro ⟨i, f⟩ ⟨j, g⟩ h
    have hc := congrArg (fun k : T ⟶ ∐ U ↦ k.left ≫ e.hom) h
    change (f.left ≫ (Sigma.ι U i).left) ≫ e.hom = (g.left ≫ (Sigma.ι U j).left) ≫ e.hom at hc
    have h' : f.left ≫ Sigma.ι V i = g.left ≫ Sigma.ι V j := by
      simpa only [Category.assoc, hι] using hc
    have he := schemeSummand_injective V (a₁ := ⟨i, f.left⟩) (a₂ := ⟨j, g.left⟩) h'
    obtain rfl : i = j := congrArg Sigma.fst he
    exact congrArg (Sigma.mk i) (MorphismProperty.Over.Hom.ext
      ((cancel_mono (Sigma.ι V i)).1 h'))
  · intro f
    obtain ⟨⟨i, g⟩, hg⟩ := schemeSummand_surjective V (f.left ≫ e.hom)
    have h : g ≫ (Sigma.ι U i).left = f.left := by
      apply (cancel_mono e.hom).1
      rw [Category.assoc, hι]
      exact hg
    have hstruct : (Sigma.ι U i).left ≫ (∐ U).hom = (U i).hom :=
      (Sigma.ι U i).hom.w
    let g' : T ⟶ U i := MorphismProperty.Over.homMk g (by
      rw [← hstruct, ← Category.assoc, h]
      exact f.hom.w)
    exact ⟨⟨i, g'⟩, MorphismProperty.Over.Hom.ext h⟩

/-- The original injection formula for the connected-source Hom equivalence. -/
@[simp]
theorem etaleSummandHomEquiv_apply {X : Scheme.{u}} {T : X.Etale} [ConnectedSpace T.left]
    {I : Type u} (U : I → X.Etale) (i : I) (f : T ⟶ U i) :
    etaleSummandHomEquiv U ⟨i, f⟩ = f ≫ Sigma.ι U i := by
  unfold etaleSummandHomEquiv
  rfl

open SmallEtaleLimitSite

variable (X : Scheme.{u})

/-- A formal stage has connected summands in the actual étale slice. -/
@[expose]
def connectedFormalStage : ObjectProperty (FormalCoproduct.{u} (Site X)) :=
  fun A ↦ ∀ i, ConnectedSpace ((inclusion X).obj (A.obj i)).left

set_option backward.isDefEq.respectTransparency false in
/-- Every actual map out of a connected formal stage is uniquely induced by a formal map.
The target may be an arbitrary formal stage. -/
def realizeHomEquiv {A B : FormalCoproduct.{u} (Site X)} (hA : connectedFormalStage X A) :
    (A ⟶ B) ≃ ((realize X).obj A ⟶ (realize X).obj B) := by
  let U := fun j ↦ (inclusion X).obj (B.obj j)
  let V := fun i ↦ (inclusion X).obj (A.obj i)
  refine Equiv.ofBijective (realize X).map ⟨?_, ?_⟩
  · intro f g h
    rw [FormalCoproduct.hom_ext_iff']
    intro i
    let := hA i
    have hi : etaleSummandHomEquiv U ⟨f.f i, (inclusion X).map (f.φ i)⟩ =
        etaleSummandHomEquiv U ⟨g.f i, (inclusion X).map (g.φ i)⟩ := by
      simp only [etaleSummandHomEquiv_apply, U, ← realize_map_chart, h]
    have e := congrArg (fun p : Σ j, V i ⟶ U j ↦
      (⟨p.1, (inclusion X).preimage p.2⟩ : Σ j, A.obj i ⟶ B.obj j))
      ((etaleSummandHomEquiv U).injective hi)
    have hEq {p q : Σ j, A.obj i ⟶ B.obj j} (hpq : p = q) :
        ∃ h : p.1 = q.1, p.2 ≫ eqToHom (congrArg B.obj h) = q.2 := by
      subst q
      exact ⟨rfl, Category.comp_id _⟩
    exact hEq (by simpa only [Functor.preimage_map] using e)
  · intro f
    let select (i : A.I) : Σ j, (inclusion X).obj (A.obj i) ⟶ U j := by
      letI := hA i
      exact (etaleSummandHomEquiv U).symm (Sigma.ι V i ≫ f)
    let g : A ⟶ B := ⟨fun i ↦ (select i).1, fun i ↦ (inclusion X).preimage (select i).2⟩
    refine ⟨g, Sigma.hom_ext (f := V) _ _ ?_⟩
    intro i
    rw [realize_map_chart]
    change (inclusion X).map ((inclusion X).preimage (select i).2) ≫ Sigma.ι U (select i).1 = _
    rw [Functor.map_preimage]
    let := hA i
    exact (etaleSummandHomEquiv (T := V i) U).apply_symm_apply _

@[simp]
theorem realizeHomEquiv_apply {A B : FormalCoproduct.{u} (Site X)}
    (hA : connectedFormalStage X A) (f : A ⟶ B) :
    realizeHomEquiv X hA f = (realize X).map f := by
  unfold realizeHomEquiv
  rfl

/-- Restrict the original realization to stages with connected summands. -/
abbrev realizeConnected : (connectedFormalStage X).FullSubcategory ⥤ X.Etale :=
  (connectedFormalStage X).ι ⋙ realize X

/-- The realization of connected formal stages in the actual étale slice is fully faithful. -/
def realizeConnectedFullyFaithful : (realizeConnected X).FullyFaithful where
  preimage {A B} f := ObjectProperty.homMk ((realizeHomEquiv (B := B.obj) X A.property).symm f)
  map_preimage {A B} f := by
    rw [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
      ← realizeHomEquiv_apply X A.property]
    exact Equiv.apply_symm_apply _ _
  preimage_map {A B} f := by
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
      ← realizeHomEquiv_apply X A.property]
    exact Equiv.symm_apply_apply _ _

end HigherToposTheory.EtaleSchemeComponents
