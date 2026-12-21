module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.StrictRowEndpoints
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.CurryUnits

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev J (m : ℕ) := (Δ[m] : SSet.{u})

def rowPrismSwap (C P : SSet.{u}) : C ⊗ (P ⊗ I) ⟶ I ⊗ (C ⊗ P) :=
  lift (snd C _ ≫ snd P I) (lift (fst C _) (snd C _ ≫ fst P I))

def rowPrismUnswap (C P : SSet.{u}) : I ⊗ (C ⊗ P) ⟶ C ⊗ (P ⊗ I) :=
  lift (snd I _ ≫ fst C P) (lift (snd I _ ≫ snd C P) (fst I _))

@[reassoc (attr := simp)] theorem rowPrismSwap_unswap (C P : SSet.{u}) :
    rowPrismSwap C P ≫ rowPrismUnswap C P = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowPrismSwap, rowPrismUnswap]
  · rw [rowPrismUnswap, Category.assoc, lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp [rowPrismSwap]

@[reassoc (attr := simp)] theorem rowPrismUnswap_swap (C P : SSet.{u}) :
    rowPrismUnswap C P ≫ rowPrismSwap C P = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowPrismSwap, rowPrismUnswap]
  · rw [rowPrismSwap, Category.assoc, lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp [rowPrismUnswap]

@[reassoc] theorem rowPrismSwap_natural (C : SSet.{u}) {P Q : SSet.{u}} (f : P ⟶ Q) :
    rowPrismSwap C P ≫ I ◁ (C ◁ f) = C ◁ (f ▷ I) ≫ rowPrismSwap C Q := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowPrismSwap]
  · rw [rowPrismSwap, lift_whiskerLeft, lift_snd, rowPrismSwap, Category.assoc, lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp

@[reassoc] theorem rowPrismSwap_face (C P : SSet.{u}) (i : Fin 2) :
    C ◁ IntervalCorrespondence.intervalFace P i ≫ rowPrismSwap C P =
      leftCylinderEndpoint i (C ⊗ P) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowPrismSwap, leftCylinderEndpoint, IntervalCorrespondence.intervalFace, SSet.comp_const]
  · rw [rowPrismSwap, Category.assoc, lift_snd, comp_lift, leftCylinderEndpoint, lift_snd]
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]

def rowVertex (C : SSet.{u}) {P : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ P) :
    C ⊗ I ⟶ C ⊗ (P ⊗ I) :=
  lift (fst C I) (lift (fst C I ≫ stdSimplex.isTerminalObj₀.from C ≫ z) (snd C I))

@[reassoc] theorem rowVertex_natural (C : SSet.{u}) {P Q : SSet.{u}}
    (z : (Δ[0] : SSet.{u}) ⟶ P) (f : P ⟶ Q) :
    rowVertex C z ≫ C ◁ (f ▷ I) = rowVertex C (z ≫ f) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowVertex]
  · rw [rowVertex, lift_whiskerLeft, lift_snd, rowVertex, lift_snd, lift_whiskerRight]
    simp only [Category.assoc]

private abbrev side (m : ℕ) : (boundary.{u} m).toSSet ⊗ I ⟶ initialPrism m :=
  Subcomplex.unionProd.ι₂ _ _

private abbrev floor (m : ℕ) : J.{u} m ⊗ initialEndpoint.toSSet ⟶ initialPrism m :=
  Subcomplex.unionProd.ι₁ _ _

private theorem initialEndpoint_color (P : SSet.{u}) :
    (snd P initialEndpoint.toSSet ≫ initialEndpoint.ι) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  have h := (stdSimplex.mem_face_iff _ _).1 x.2.2 i
  exact (Finset.mem_singleton.mp h)


private theorem endpointFactor (P : SSet.{u}) :
    P ◁ initialEndpoint.ι =
      fst P initialEndpoint.toSSet ≫ IntervalCorrespondence.intervalFace P 0 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simpa only [Category.assoc, whiskerLeft_snd, IntervalCorrespondence.intervalFace, lift_snd,
      SSet.comp_const] using initialEndpoint_color P

private theorem intervalFace_natural {A B : SSet.{u}} (j : A ⟶ B) :
    IntervalCorrespondence.intervalFace A 0 ≫ j ▷ I =
      j ≫ IntervalCorrespondence.intervalFace B 0 := intervalFace_whiskerRight j 0

private abbrev zeroSection (m : ℕ) : J.{u} m ⟶ J m ⊗ initialEndpoint.toSSet :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ (stdSimplex.faceSingletonIso (0 : Fin 2)).hom)

private theorem zeroSection_factor (m : ℕ) :
    zeroSection.{u} m ≫ J m ◁ initialEndpoint.ι = IntervalCorrespondence.intervalFace (J m) 0 := by
  rw [endpointFactor, lift_fst_assoc, Category.id_comp]

/-- Fill a row in the fixed correspondence while keeping the boundary
and the full identity sheet. This works in every positive dimension. -/
theorem fillFixedRightPrism {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) (hp : IsCocartesianFibration (totalOver g).hom)
    (n : ℕ) (E : C ⊗ ((boundary (n + 1)).toSSet ⊗ I) ⟶ (totalOver g).left)
    (hE : E ≫ (totalOver g).hom = snd C _ ≫ snd _ I)
    (h₀ : C ◁ IntervalCorrespondence.intervalFace (boundary (n + 1)).toSSet 0 ≫ E =
      fst C _ ≫ (correspondence g).sourceInclusion)
    (z : I ⟶ (boundary (n + 1)).toSSet ⊗ I)
    (hz : z ≫ (boundary (n + 1)).ι ▷ I = prismVerticalEdge (n + 1))
    (he : ∀ x : C _⦋0⦌, IsCocartesianEdge (totalOver g).hom
      (lift (SSet.const x) z ≫ E)) :
    ∃ V : C ⊗ (J (n + 1) ⊗ I) ⟶ (totalOver g).left,
      C ◁ ((boundary (n + 1)).ι ▷ I) ≫ V = E ∧
      C ◁ IntervalCorrespondence.intervalFace (J (n + 1)) 0 ≫ V =
        fst C _ ≫ (correspondence g).sourceInclusion ∧
      V ≫ (totalOver g).hom = snd C _ ≫ snd _ I := by
  let m := n + 1
  let P := Subcomplex.unionProd.isPushout (boundary.{u} m) initialEndpoint
  let F : C ⊗ (J m ⊗ initialEndpoint.toSSet) ⟶ (totalOver g).left :=
    fst C _ ≫ (correspondence g).sourceInclusion
  have hGlue : (boundary m).ι ▷ initialEndpoint.toSSet ≫ curry F =
      (boundary m).toSSet ◁ initialEndpoint.ι ≫ curry E := by
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry, F, whiskerLeft_fst_assoc]
    rw [endpointFactor, whiskerLeft_comp_assoc, h₀, whiskerLeft_fst_assoc]
  let d := P.desc (curry F) (curry E) hGlue
  let b := curry (snd C (J m ⊗ I) ≫ snd (J m) I)
  have hd : d ≫ (ihom C).map (totalOver g).hom = (initialPrism m).ι ≫ b := by
    simp only [initialPrism]
    apply P.hom_ext
    · rw [← Category.assoc, P.inl_desc, Subcomplex.unionProd.ι₁_ι_assoc]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry]
      change (fst C _ ≫ (correspondence g).sourceInclusion) ≫ (totalOver g).hom =
        C ◁ (J m ◁ initialEndpoint.ι) ≫ snd C _ ≫ snd (J m) I
      rw [Category.assoc, rowSourceInclusion_over, SSet.comp_const, whiskerLeft_snd_assoc,
        whiskerLeft_snd, initialEndpoint_color, SSet.comp_const]
    · rw [← Category.assoc, P.inr_desc, Subcomplex.unionProd.ι₂_ι_assoc]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, hE,
        whiskerLeft_snd_assoc, whiskerRight_snd]
  have hz' : initialPrismVerticalEdge n = z ≫ side m := by
    apply (cancel_mono (initialPrism m).ι).1
    rw [initialPrismVerticalEdge_ι, Category.assoc]
    change _ = z ≫ Subcomplex.unionProd.ι₂ (boundary m) initialEndpoint ≫ _
    simp only [initialPrism, Subcomplex.unionProd.ι₂_ι]
    exact hz.symm
  have hEdge (x : C _⦋0⦌) : IsCocartesianEdge (totalOver g).hom
      (initialPrismVerticalEdge n ≫ d ≫ evalAtVertex x _) := by
    rw [hz', Category.assoc, ← Category.assoc (side m), P.inr_desc]
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    exact he x
  obtain ⟨v, hv, hb⟩ := fillInitialRowPrism (isCartesianFibration_totalOver g) hp n d b hd hEdge
  simp only [initialPrism] at hv
  have hSide : (boundary m).ι ▷ I ≫ v = curry E := by
    rw [← Subcomplex.unionProd.ι₂_ι (boundary m) initialEndpoint, Category.assoc, hv, P.inr_desc]
  have hFloor : (J m ◁ initialEndpoint.ι) ≫ v = curry F := by
    rw [← Subcomplex.unionProd.ι₁_ι (boundary m) initialEndpoint, Category.assoc, hv, P.inl_desc]
  refine ⟨uncurry v, ?_, ?_, ?_⟩
  · simpa only [uncurry_natural_left, uncurry_curry] using congrArg uncurry hSide
  · rw [← zeroSection_factor, whiskerLeft_comp_assoc, ← uncurry_natural_left, hFloor,
      uncurry_curry]
    change C ◁ zeroSection m ≫ fst C _ ≫ (correspondence g).sourceInclusion = _
    rw [whiskerLeft_fst_assoc]
  · simpa only [uncurry_natural_right, uncurry_curry, b] using congrArg uncurry hb

end

end HigherToposTheory.AdjointFunctorCategories
