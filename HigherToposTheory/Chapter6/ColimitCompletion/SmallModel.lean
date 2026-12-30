module

public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion

/-!
# Small models

Transport of `κ`-closedness along categorical equivalences and universe lifts, and small models
of quasicategories in `SSet.{u + 1}` whose isomorphism classes are met by a small family
spanning a degreewise small full subcategory.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift isKappaSmall_ulift_iff
  quasicategory_ulift_iff)
open HigherToposTheory.IndAmbient (lift liftCone descendCone liftCone_descendCone liftCone_diagram
  isColimitDiagram_liftCone_iff shrinkLiftIso)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.ColimitCompletion

noncomputable section

/-- `κ`-closedness is invariant under categorical equivalence. -/
theorem IsKappaClosed.of_categoricalEquivalences {A B : SSet.{v}} [B.Quasicategory] {e : A ⟶ B}
    (he : SSet.categoricalEquivalences e) {κ : Cardinal.{w}} (hA : IsKappaClosed A κ) :
    IsKappaClosed B κ := by
  let : A.Quasicategory := hA.quasicategory
  refine ⟨inferInstance, hA.isRegular, fun {K} hK p ↦ ?_⟩
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_of_categoricalEquivalences he
    (fun d ↦ hA.exists_colimitDiagram hK d) p
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- `κ`-closedness descends along the universe lift. -/
theorem IsKappaClosed.of_lift {D : SSet.{u}} {κ : Cardinal.{v}}
    (h : IsKappaClosed (lift.{u, w}.obj D) κ) : IsKappaClosed D κ := by
  have hq : D.Quasicategory := (quasicategory_ulift_iff D).1 h.quasicategory
  refine ⟨hq, h.isRegular, fun {K} hK p ↦ ?_⟩
  have hK' : HasCardinalLT (lift.{u, w}.obj K).N κ := (isKappaSmall_ulift_iff K κ).2 hK
  obtain ⟨f, hf, hc⟩ := h.exists_colimitDiagram hK' (lift.map p)
  let c := descendCone.{u, w} f
  have hlc : liftCone.{u, w} c = f := liftCone_descendCone f
  have hbase : simplicialRightConeDiagram.app K ≫ c = p := by
    apply (fullyFaithfulSSetULift.{u, w}).map_injective
    rw [← liftCone_diagram, hlc]
    exact hf
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hbase⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact (isColimitDiagram_liftCone_iff c).1 (hlc ▸ hc)

/-- The full subcategory spanned by the values of a family of vertices. -/
abbrev rangeSubcategory {Z : SSet.{v}} {I : Type u} (V : I → Z _⦋0⦌) : Z.Subcomplex :=
  fullSubcategory Z fun X ↦ HomotopyCategory.objEquiv X ∈ Set.range V

/-- The full subcategory on a `u`-small family of vertices of a simplicial set mapping
injectively to one whose simplices with prescribed vertices form `u`-small types is degreewise
`u`-small. -/
theorem small_rangeSubcategory_of_mono {Z P : SSet.{v}} (φ : Z ⟶ P) [Mono φ] {I : Type u}
    (V : I → Z _⦋0⦌)
    (hP : ∀ (d : SimplexCategoryᵒᵖ) (v : Fin (d.unop.len + 1) → P _⦋0⦌),
      Small.{u} {z : P.obj d // ∀ k, P.map (SimplexCategory.const ⦋0⦌ d.unop k).op z = v k}) :
    FunctorToTypes.Small.{u} (rangeSubcategory V : SSet.{v}) := by
  let : Small.{u} (Set.range V) :=
    small_of_surjective (f := fun i ↦ ⟨V i, Set.mem_range_self i⟩)
      (by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩)
  intro d
  let vert (z : (rangeSubcategory V : SSet.{v}).obj d) (k : Fin (d.unop.len + 1)) : Set.range V :=
    ⟨Z.map (SimplexCategory.const ⦋0⦌ d.unop k).op z.val,
      z.property (SimplexCategory.const ⦋0⦌ d.unop k)⟩
  let S (w : Fin (d.unop.len + 1) → Set.range V) :=
    {z : P.obj d // ∀ k, P.map (SimplexCategory.const ⦋0⦌ d.unop k).op z = φ.app _ (w k).val}
  let : ∀ w, Small.{u} (S w) := fun w ↦ hP d fun k ↦ φ.app _ (w k).val
  have hinj : Function.Injective (φ.app d) :=
    (mono_iff_injective (φ.app d)).1 (inferInstance : Mono (φ.app d))
  let f (z : (rangeSubcategory V : SSet.{v}).obj d) : Σ w, S w :=
    ⟨vert z, φ.app d z.val, fun k ↦ by
      change (φ.app d ≫ P.map _) z.val = (Z.map _ ≫ φ.app _) z.val
      rw [φ.naturality]⟩
  exact small_of_injective (f := f) fun a b h ↦
    Subtype.ext (hinj (congrArg (fun t : Σ w, S w ↦ t.2.val) h))

/-- A quasicategory in `SSet.{u + 1}` whose isomorphism classes are met by a `u`-small family
spanning a degreewise `u`-small full subcategory has a model in `SSet.{u}`. -/
theorem exists_smallModel {Z : SSet.{u + 1}} [Z.Quasicategory] {I : Type u} (V : I → Z _⦋0⦌)
    [FunctorToTypes.Small.{u} (rangeSubcategory V : SSet.{u + 1})]
    (hV : ∀ z : Z _⦋0⦌, ∃ i, Nonempty (HomotopyCategory.mk (V i) ≅ HomotopyCategory.mk z)) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory) (i : lift.{u, u + 1}.obj D ⟶ Z),
      SSet.categoricalEquivalences i := by
  let R := rangeSubcategory V
  let C : SSet.{u + 1} := R
  let D : SSet.{u} := FunctorToTypes.shrink.{u} C
  let e : lift.{u, u + 1}.obj D ≅ C := shrinkLiftIso.{u, u + 1} C
  let : C.Quasicategory := fullSubcategory_quasicategory _
  have hD : D.Quasicategory := (quasicategory_ulift_iff _).1
    (let _ : InnerFibration e.hom := ⟨innerFibrations.of_isIso _⟩
     quasicategory_of_innerFibration e.hom)
  refine ⟨D, hD, e.hom ≫ R.ι, ?_⟩
  refine SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) ?_
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  refine (SimplicialMap.isGeometricEquivalence_iff R.ι).2
    ⟨isFullyFaithful_fullSubcategory_ι _, ⟨fun z ↦ ?_⟩⟩
  obtain ⟨i, ⟨g⟩⟩ := hV (HomotopyCategory.objEquiv z)
  let x : C _⦋0⦌ := ⟨V i, (mem_fullSubcategory_obj_zero _ _).2 (Set.mem_range_self i)⟩
  exact ⟨HomotopyCategory.mk x, ⟨g⟩⟩

end

end HigherToposTheory.ColimitCompletion
