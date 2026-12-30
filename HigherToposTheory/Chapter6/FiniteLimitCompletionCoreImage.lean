module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionComponents
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter6.FiniteLimitCompletionCore

/-!
# The image of the lifted core of a full functor subcategory

The actual map to the enriched Hom is mono. Its range is the full simplicial
subcomplex on the original functors satisfying the chosen property.
-/

public section

open CategoryTheory EnrichedCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

private theorem core_fullSubcategory_mem {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) {n : SimplexCategoryᵒᵖ}
    (s : (equivalenceCore X).toSSet.obj n)
    (hs : s.val ∈ (fullSubcategory X P).obj n) :
    (⟨s.val, hs⟩ : (fullSubcategory X P).toSSet.obj n) ∈
      (equivalenceCore (fullSubcategory X P).toSSet).obj n := by
  let F := fullSubcategory X P
  let i := F.ι
  let : F.toSSet.Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  let : (mapHomotopyCategory i).ReflectsIsomorphisms := ff.reflectsIsomorphisms
  intro θ
  let e := Edge.mk' (F.toSSet.map θ.op ⟨s.val, hs⟩)
  have he : (e.map i).edge ∈ (equivalenceCore X).obj (op ⦋1⦌) := by
    rw [Edge.map_edge, Edge.mk'_edge]
    exact edge_mem_equivalenceCore_iff.2 (s.property θ)
  have : IsIso ((mapHomotopyCategory i).map (HomotopyCategory.homMk e)) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk (e.map i)).1 he
  exact (isIso_homMk_iff_nonempty_invStruct e).1
    (isIso_of_reflects_iso _ (mapHomotopyCategory i))

private theorem coreMap_fullSubcategory_preimage {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) {n : SimplexCategoryᵒᵖ}
    (s : (equivalenceCore X).toSSet.obj n) :
    s ∈ Set.range ((equivalenceCoreMap (fullSubcategory X P).ι).app n) ↔
      s.val ∈ (fullSubcategory X P).obj n := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.val.property
  · intro hs
    refine ⟨⟨⟨s.val, hs⟩, core_fullSubcategory_mem P s hs⟩, ?_⟩
    apply Subtype.ext
    rfl

private theorem coreHomIso_vertex (C E : SmallQuasicategory.{u})
    (s : (C ⟶[SSet.{u+1}] E) _⦋0⦌) :
    (((catInfinity.homIsoULiftEquivalenceCore C E).hom.app _ s).down).val =
      functionSpaceVertexEquiv C.val E.val (catInfinity.homVertexEquiv C E s) := by
  let h := catInfinity.homIsoULiftEquivalenceCore C E
  let v := (h.hom.app _ s).down.val
  let g := (functionSpaceVertexEquiv C.val E.val).symm v
  let F := SSet.uliftFunctor.{u+1,u}
  have hw := congrArg (fun a ↦ a.app (op ⦋0⦌) s) (catInfinity.homIsoULiftEquivalenceCore_hom_comp C E)
  change (simplicialULiftExpComparison.{u,u+1} C.val E.val).app _ (ULift.up v) =
    (catInfinity.homInclusion C E).app _ s at hw
  have hv : functionSpaceVertexEquiv C.val E.val g = v := Equiv.apply_symm_apply _ _
  rw [← hv, simplicialULiftExpComparison_vertex, catInfinity.homInclusion_app_vertex] at hw
  have h' : functionSpaceVertexEquiv (F.obj C.val) (F.obj E.val) (F.map g) =
      functionSpaceVertexEquiv (F.obj C.val) (F.obj E.val) (F.map (catInfinity.homVertexEquiv C E s)) :=
    hw
  have hm := (functionSpaceVertexEquiv _ _).injective h'
  have hg : g = catInfinity.homVertexEquiv C E s := by
    ext n a
    exact congrArg ULift.down (congrArg (fun k : F.obj C.val ⟶ F.obj E.val ↦ k.app n (ULift.up a)) hm)
  exact hv.symm.trans (congrArg (functionSpaceVertexEquiv C.val E.val) hg)

private theorem liftFunctorCoreToHom_homIso (C E : SmallQuasicategory.{u})
    (P : (C.val ⟶ E.val) → Prop) :
    liftFunctorCoreToHom C E P ≫ (catInfinity.homIsoULiftEquivalenceCore C E).hom =
      completionUniverseLift.map (equivalenceCoreMap (functorSubcategory C.val E.val P).ι) := by
  unfold liftFunctorCoreToHom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem range_app_comp_iso_iff {A B D : SSet.{u}} (f : A ⟶ B) (e : B ≅ D)
    {n : SimplexCategoryᵒᵖ} (b : B.obj n) :
    b ∈ Set.range (f.app n) ↔ e.hom.app n b ∈ Set.range ((f ≫ e.hom).app n) := by
  have hi : Function.Injective (e.hom.app n) := by
    let _ := e.isIso_hom
    exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app e.hom).1 (show Mono e.hom by infer_instance) n)
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, hi ha⟩

private theorem range_app_lift_iff {A B : SSet.{u}} (f : A ⟶ B) {n : SimplexCategoryᵒᵖ}
    (s : (completionUniverseLift.obj B).obj n) :
    s ∈ Set.range ((completionUniverseLift.map f).app n) ↔ s.down ∈ Set.range (f.app n) := by
  constructor
  · rintro ⟨⟨a⟩, ha⟩
    exact ⟨a, congrArg ULift.down ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨ULift.up a, congrArg ULift.up ha⟩

set_option maxHeartbeats 900000 in
private theorem liftCoreToHom_range_iff (C E : SmallQuasicategory.{u})
    (P : (C.val ⟶ E.val) → Prop) {n : SimplexCategoryᵒᵖ}
    (s : (C ⟶[SSet.{u+1}] E).obj n) :
    s ∈ Set.range ((liftFunctorCoreToHom C E P).app n) ↔
      ∀ v : ⦋0⦌ ⟶ n.unop, P (catInfinity.homVertexEquiv C E ((C ⟶[SSet.{u+1}] E).map v.op s)) := by
  let X := (ihom C.val).obj E.val
  let : E.val.Quasicategory := E.property
  let : X.Quasicategory := quasicategory_ihom _ _
  let h := catInfinity.homIsoULiftEquivalenceCore C E
  let s' := (h.hom.app n s).down
  rw [range_app_comp_iso_iff (liftFunctorCoreToHom C E P) h, liftFunctorCoreToHom_homIso,
    range_app_lift_iff]
  unfold functorSubcategory
  rw [coreMap_fullSubcategory_preimage]
  change (∀ v : ⦋0⦌ ⟶ n.unop, P ((functionSpaceVertexEquiv C.val E.val).symm (X.map v.op s'.val))) ↔ _
  have hn (v : ⦋0⦌ ⟶ n.unop) :
      X.map v.op s'.val =
        functionSpaceVertexEquiv C.val E.val (catInfinity.homVertexEquiv C E ((C ⟶[SSet.{u+1}] E).map v.op s)) := by
    have he := NatTrans.naturality_apply h.hom v.op s
    have he' := congrArg (fun z ↦ z.down.val) he
    exact he'.symm.trans (coreHomIso_vertex C E _)
  simp only [hn, Equiv.symm_apply_apply]

/-- The lifted core has exactly the prescribed vertices, with the actual
enriched Hom retaining all simplices on those vertices. -/
theorem range_liftFunctorCoreToHom (C E : SmallQuasicategory.{u}) (P : (C.val ⟶ E.val) → Prop) :
    Subcomplex.range (liftFunctorCoreToHom C E P) =
      fullSubcategory (C ⟶[SSet.{u+1}] E)
        (fun z ↦ P (catInfinity.homVertexEquiv C E (HomotopyCategory.objEquiv z))) := by
  ext n s
  exact liftCoreToHom_range_iff C E P s

private theorem mono_equivalenceCoreMap {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (equivalenceCoreMap f) := by
  have h : Mono (equivalenceCoreMap f ≫ (equivalenceCore B).ι) := by
    rw [equivalenceCoreMap_ι]
    infer_instance
  exact mono_of_mono _ (equivalenceCore B).ι

private theorem mono_lift {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (completionUniverseLift.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  have hi := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 (show Mono f by infer_instance) n)
  rintro ⟨a⟩ ⟨b⟩ h
  exact congrArg ULift.up (hi (congrArg ULift.down h))

instance mono_liftFunctorCoreToHom (C E : SmallQuasicategory.{u}) (P : (C.val ⟶ E.val) → Prop) :
    Mono (liftFunctorCoreToHom C E P) := by
  let i := (functorSubcategory C.val E.val P).ι
  let _ : Mono (equivalenceCoreMap i) := mono_equivalenceCoreMap i
  let _ : Mono (completionUniverseLift.map (equivalenceCoreMap i)) := mono_lift _
  unfold liftFunctorCoreToHom
  exact mono_comp (completionUniverseLift.map (equivalenceCoreMap i)) _

end

end HigherToposTheory.FiniteLimitColimit
