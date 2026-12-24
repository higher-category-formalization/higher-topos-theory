module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.CoherentNerveEdge
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts

/-!
# Lifting through the nerve of a fully faithful simplicial functor

Let `i : A ⟶ D` be a simplicial functor that is an isomorphism on simplicial Homs. A map to the
coherent nerve of `D` whose vertices lie in the image of `i` lifts to the coherent nerve of `A`
(`exists_nerve_lift`). If `i` is also injective on objects and the simplicial Homs are Kan
complexes, then maps to the coherent nerve of `A` are homotopic if their composites with the nerve
of `i` are (`areHomotopic_of_comp_nerve`).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A B D : SmallSimplicialCategory.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial functor lifts through a fully faithful one if its values on objects do. -/
theorem exists_simplicialFunctor_lift (i : A ⟶ D) (hi : ∀ x y, IsIso (i.map x y)) (Φ : B ⟶ D)
    (o : B → A) (ho : ∀ b, Φ.obj b = i.obj (o b)) :
    ∃ Ψ : B ⟶ A, Ψ ≫ i = Φ := by
  obtain ⟨obj, map, hid, hcomp⟩ := Φ
  obtain rfl : obj = fun b ↦ i.obj (o b) := funext ho
  let Ψ : B ⟶ A :=
    { obj := o
      map x y := map x y ≫ inv (i.map (o x) (o y))
      map_id x := by
        rw [← Category.assoc, hid, IsIso.comp_inv_eq]
        exact (i.map_id (o x)).symm
      map_comp x y z := by
        rw [← Category.assoc, hcomp, IsIso.comp_inv_eq, Category.assoc, i.map_comp,
          ← Category.assoc, tensorHom_comp_tensorHom]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }
  refine ⟨Ψ, EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)⟩
  change (map x y ≫ inv (i.map (o x) (o y))) ≫ i.map _ _ ≫ 𝟙 _ = map x y
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful simplicial functor that is injective on objects is a monomorphism. -/
theorem mono_of_fullyFaithful (i : A ⟶ D) (hi : ∀ x y, IsIso (i.map x y))
    (hinj : Function.Injective i.obj) : Mono i := by
  refine ⟨fun {B} Φ Ψ h ↦ ?_⟩
  obtain ⟨obj, map, hid, hcomp⟩ := Φ
  obtain ⟨obj', map', hid', hcomp'⟩ := Ψ
  obtain rfl : obj = obj' := funext fun b ↦ hinj (congrArg (fun F : B ⟶ D ↦ F.obj b) h)
  have hmap : map = map' := by
    funext x y
    have h' := congrArg (fun F : B ⟶ D ↦ F) h
    have key : (fun x y ↦ map x y ≫ i.map (obj x) (obj y)) =
        fun x y ↦ map' x y ≫ i.map (obj x) (obj y) := by
      injection h'
    exact (cancel_mono (i.map (obj x) (obj y))).1 (congrFun (congrFun key x) y)
  subst hmap
  rfl

/-- The vertices of the unit are the objects of the realization. -/
theorem coherentNerveVertexEquiv_realizationUnit {X : SSet.{u}} (x : X _⦋0⦌) :
    coherentNerveVertexEquiv (coherentRealization.obj X)
      ((coherentRealizationAdjunction.unit.app X).app (op ⦋0⦌) x) =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x := by
  rw [coherentNerveVertexEquiv_apply]
  refine (congrArg (coherentRealizationAdjunction.counit.app _).obj
    (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso
      (coherentRealizationAdjunction.unit.app X) x).symm).trans ?_
  exact congrArg (fun G : coherentRealization.obj X ⟶ coherentRealization.obj X ↦ G.obj
    (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x))
    (coherentRealizationAdjunction.left_triangle_components X)

/-- A map to the coherent nerve of `D` lifts through the nerve of a fully faithful functor
`A ⟶ D` if its values on vertices do. -/
theorem exists_nerve_lift (i : A ⟶ D) (hi : ∀ x y, IsIso (i.map x y)) {X : SSet.{u}}
    (χ : X ⟶ simplicialNerveFunctor.obj D)
    (h : ∀ x : X _⦋0⦌, ∃ a : A, coherentNerveVertexEquiv D (χ.app (op ⦋0⦌) x) = i.obj a) :
    ∃ χ' : X ⟶ simplicialNerveFunctor.obj A, χ' ≫ simplicialNerveFunctor.map i = χ := by
  let Φ := (coherentRealizationAdjunction.homEquiv _ _).symm χ
  have hχ : χ = coherentRealizationAdjunction.unit.app X ≫ simplicialNerveFunctor.map Φ := by
    have h := coherentRealizationAdjunction.homEquiv_unit X _ Φ
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hΦ (x : X _⦋0⦌) : coherentNerveVertexEquiv D (χ.app (op ⦋0⦌) x) =
      Φ.obj (RightMappingComparison.vertex coherentRealization
        coherentRealizationObjectsIso x) := by
    rw [← coherentNerveVertexEquiv_realizationUnit, ← coherentNerveVertexEquiv_naturality]
    exact congrArg _ (congrArg (fun f : X ⟶ _ ↦ f.app (op ⦋0⦌) x) hχ)
  have ho (b : coherentRealization.obj X) : ∃ a : A, Φ.obj b = i.obj a := by
    let x := coherentRealizationObjectsIso.hom.app X b
    have hb : RightMappingComparison.vertex coherentRealization
        coherentRealizationObjectsIso x = b :=
      congrArg (fun f ↦ f b) (congrArg (fun α ↦ α.app X) coherentRealizationObjectsIso.hom_inv_id)
    obtain ⟨a, ha⟩ := h x
    exact ⟨a, by rw [← ha, hΦ, hb]⟩
  choose o ho using ho
  obtain ⟨Ψ, hΨ⟩ := exists_simplicialFunctor_lift i hi Φ o ho
  refine ⟨coherentRealizationAdjunction.homEquiv _ _ Ψ, ?_⟩
  rw [← Adjunction.homEquiv_naturality_right, hΨ, Equiv.apply_symm_apply]

/-- The nerve of a fully faithful simplicial functor that is injective on objects reflects
homotopy of maps. -/
theorem areHomotopic_of_comp_nerve (i : A ⟶ D) (hi : ∀ x y, IsIso (i.map x y))
    (hinj : Function.Injective i.obj) (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    {X : SSet.{u}} {f g : X ⟶ simplicialNerveFunctor.obj A}
    (h : AreHomotopic (f ≫ simplicialNerveFunctor.map i) (g ≫ simplicialNerveFunctor.map i)) :
    AreHomotopic f g := by
  let : (simplicialNerveFunctor.obj A).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} A) _ _ hA
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _ hD
  have := mono_of_fullyFaithful i hi hinj
  have : simplicialNerveFunctor.{u}.IsRightAdjoint := coherentRealizationAdjunction.isRightAdjoint
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hv (k : X ⟶ simplicialNerveFunctor.obj A) (t : coherentIso.{u} _⦋0⦌)
      (ht : lift (𝟙 X) (SSet.const t) ≫ H = k ≫ simplicialNerveFunctor.map i) (x : X _⦋0⦌) :
      coherentNerveVertexEquiv D (H.app (op ⦋0⦌) (x, t)) =
        i.obj (coherentNerveVertexEquiv A (k.app (op ⦋0⦌) x)) := by
    rw [← coherentNerveVertexEquiv_naturality]
    apply congrArg
    have h := congrArg (fun f : X ⟶ simplicialNerveFunctor.obj D ↦ f.app (op ⦋0⦌) x) ht
    have hc : (SSet.const t : X ⟶ coherentIso.{u}).app (op ⦋0⦌) x = t :=
      ComposableArrows.ext₀ rfl
    refine Eq.trans ?_ h
    change _ = H.app (op ⦋0⦌) (x, (SSet.const t : X ⟶ coherentIso.{u}).app (op ⦋0⦌) x)
    rw [hc]
  obtain ⟨H', hH⟩ := exists_nerve_lift i hi H (by
    rintro ⟨x, t⟩
    obtain rfl | rfl : t = coherentIso.x₀ ∨ t = coherentIso.x₁ := by
      have ht : ∀ w : WalkingIso.{u}, w = WalkingIso.zero ∨ w = WalkingIso.one :=
        fun w ↦ WalkingIso.rec (.inl rfl) (.inr rfl) w
      exact (ht (t.obj 0)).imp ComposableArrows.ext₀ ComposableArrows.ext₀
    · exact ⟨_, hv f _ h₀ x⟩
    · exact ⟨_, hv g _ h₁ x⟩)
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · rw [← cancel_mono (simplicialNerveFunctor.map i), Category.assoc, hH, h₀]
  · rw [← cancel_mono (simplicialNerveFunctor.map i), Category.assoc, hH, h₁]

end

end HigherToposTheory
