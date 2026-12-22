module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CategoricalIntervals
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.CoproductColimits
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Products of adjunctions

The strict product of a family of adjunctions between quasicategories is an adjunction, and the
strict product of fully faithful functors between quasicategories is fully faithful. Together they
show that a product of localizations is a localization. This is used for products of ∞-topoi,
[HTT Proposition 6.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621), where HTT argues
differently, by the criterion 6.1.0.6 (2).

An adjunction is presented by a correspondence `Mᵢ → Δ¹`. The correspondence of the product is the
fibre product of the `Mᵢ` over `Δ¹`. A map into it is a map to `Δ¹` with a lift to each `Mᵢ`, so
outer and inner horns are filled one factor at a time.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {ι : Type u}

namespace ProductCorrespondence

variable {M : ι → SSet.{u}} (p : ∀ i, M i ⟶ (Δ[1] : SSet.{u}))

/-- The fibre product of a family over `Δ¹`. For the empty family it is `Δ¹`. -/
private abbrev total : SSet.{u} :=
  pullback (Limits.Pi.map p) (Pi.lift fun _ : ι ↦ 𝟙 (Δ[1] : SSet.{u}))

private abbrev projection : total p ⟶ (Δ[1] : SSet.{u}) := pullback.snd _ _

private abbrev factor (i : ι) : total p ⟶ M i := pullback.fst _ _ ≫ Pi.π M i

private theorem factor_comp (i : ι) : factor p i ≫ p i = projection p := by
  have h := congrArg (· ≫ Pi.π (fun _ : ι ↦ (Δ[1] : SSet.{u})) i)
    (pullback.condition (f := Limits.Pi.map p) (g := Pi.lift fun _ : ι ↦ 𝟙 (Δ[1] : SSet.{u})))
  simpa only [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π, Category.comp_id] using h

variable {p}

private theorem total_hom_ext {Z : SSet.{u}} {f g : Z ⟶ total p}
    (h : ∀ i, f ≫ factor p i = g ≫ factor p i) (h' : f ≫ projection p = g ≫ projection p) :
    f = g := by
  apply pullback.hom_ext
  · apply Pi.hom_ext
    intro i
    simpa only [Category.assoc] using h i
  · exact h'

private def totalLift {Z : SSet.{u}} (b : Z ⟶ (Δ[1] : SSet.{u})) (f : ∀ i, Z ⟶ M i)
    (h : ∀ i, f i ≫ p i = b) : Z ⟶ total p :=
  pullback.lift (Pi.lift f) b (by
    apply Pi.hom_ext
    intro i
    simp [h i])

@[reassoc]
private theorem totalLift_factor {Z : SSet.{u}} (b : Z ⟶ (Δ[1] : SSet.{u})) (f : ∀ i, Z ⟶ M i)
    (h : ∀ i, f i ≫ p i = b) (i : ι) : totalLift b f h ≫ factor p i = f i := by
  rw [totalLift, factor, pullback.lift_fst_assoc, Pi.lift_comp_π]

@[reassoc]
private theorem totalLift_projection {Z : SSet.{u}} (b : Z ⟶ (Δ[1] : SSet.{u}))
    (f : ∀ i, Z ⟶ M i) (h : ∀ i, f i ≫ p i = b) : totalLift b f h ≫ projection p = b :=
  pullback.lift_snd _ _ _

/-- Lifting problems against the fibre product are solved one factor at a time. -/
private theorem hasLift_projection {A B : SSet.{u}} {j : A ⟶ B} {d : A ⟶ total p}
    {c : B ⟶ (Δ[1] : SSet.{u})} (sq : CommSq d j (projection p) c)
    (h : ∀ i (sq' : CommSq (d ≫ factor p i) j (p i) c), sq'.HasLift) : sq.HasLift := by
  have hsq (i : ι) : CommSq (d ≫ factor p i) j (p i) c :=
    ⟨by rw [Category.assoc, factor_comp, sq.w]⟩
  let l (i : ι) := ((h i (hsq i)).exists_lift).some
  refine ⟨⟨⟨totalLift c (fun i ↦ (l i).l) fun i ↦ (l i).fac_right, ?_,
    totalLift_projection _ _ _⟩⟩⟩
  apply total_hom_ext
  · intro i
    rw [Category.assoc, totalLift_factor, (l i).fac_left]
  · rw [Category.assoc, totalLift_projection, sq.w]

private theorem innerFibration_projection (h : ∀ i, InnerFibration (p i)) :
    InnerFibration (projection p) := by
  refine (innerFibration_iff _).2 fun _ _ j hj ↦ ⟨fun {d c} sq ↦
    hasLift_projection sq fun i sq' ↦ ?_⟩
  have := (innerFibration_iff _).1 (h i) j hj
  exact this.sq_hasLift sq'

private theorem isCartesianEdge_projection {e : (Δ[1] : SSet.{u}) ⟶ total p}
    (h : ∀ i, IsCartesianEdge (p i) (e ≫ factor p i)) : IsCartesianEdge (projection p) e := by
  refine (isCartesianEdge_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
      fun n d c sq hd ↦ hasLift_projection sq fun i sq' ↦ ?_)
  refine (LeanFormalizations.Quasicategories.isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1
    ((isCartesianEdge_iff_shared _ _).1 (h i)) n sq' ?_
  rw [← hd, Category.assoc]

private theorem isCocartesianEdge_projection {e : (Δ[1] : SSet.{u}) ⟶ total p}
    (h : ∀ i, IsCocartesianEdge (p i) (e ≫ factor p i)) : IsCocartesianEdge (projection p) e := by
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    fun n d c sq hd ↦ hasLift_projection sq fun i sq' ↦ ?_
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 (h i) n sq' ?_
  rw [← hd, Category.assoc]

private theorem isCartesianFibration_projection (h : ∀ i, IsCartesianFibration (p i)) :
    IsCartesianFibration (projection p) := by
  refine ⟨innerFibration_projection fun i ↦ (h i).1, fun f y hy ↦ ?_⟩
  choose e he₀ he₁ he using fun i ↦ (h i).2 f (y ≫ factor p i) (by
    rw [Category.assoc, factor_comp, hy])
  refine ⟨totalLift f e he₁, ?_, totalLift_projection _ _ _, isCartesianEdge_projection fun i ↦ ?_⟩
  · apply total_hom_ext
    · intro i
      rw [Category.assoc, totalLift_factor, he₀]
    · rw [Category.assoc, totalLift_projection, hy]
  · rw [totalLift_factor]
    exact he i

section Endpoints

variable {C : ι → SSet.{u}} (k : Fin 2)

/-- The endpoint fibre of the fibre product is the product of the endpoint fibres. -/
private def endpoint (s : ∀ i, C i ⟶ correspondenceFiber (p i) k) :
    ∏ᶜ C ⟶ correspondenceFiber (projection p) k :=
  pullback.lift (totalLift (SSet.const (stdSimplex.obj₀Equiv.symm k))
      (fun i ↦ Pi.π C i ≫ s i ≫ pullback.fst _ _) fun i ↦ by
        rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
          SSet.comp_const])
    (stdSimplex.isTerminalObj₀.from _) (by rw [totalLift_projection, SSet.comp_const])

private theorem endpoint_factor (s : ∀ i, C i ⟶ correspondenceFiber (p i) k) (i : ι) :
    (endpoint k s ≫ pullback.fst _ _) ≫ factor p i = Pi.π C i ≫ s i ≫ pullback.fst _ _ := by
  rw [endpoint, pullback.lift_fst, totalLift_factor]

private def fiberFactor (i : ι) :
    correspondenceFiber (projection p) k ⟶ correspondenceFiber (p i) k :=
  pullback.lift (pullback.fst _ _ ≫ factor p i) (pullback.snd _ _) (by
    rw [Category.assoc, factor_comp, pullback.condition])

private theorem isIso_endpoint (s : ∀ i, C i ⟶ correspondenceFiber (p i) k)
    (h : ∀ i, IsIso (s i)) : IsIso (endpoint k s) := by
  refine ⟨Pi.lift fun i ↦ fiberFactor k i ≫ inv (s i), ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    have : endpoint k s ≫ fiberFactor k i = Pi.π C i ≫ s i := by
      apply pullback.hom_ext
      · rw [Category.assoc, fiberFactor, pullback.lift_fst, ← Category.assoc, endpoint_factor,
          Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc, this, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · apply total_hom_ext
      · intro i
        rw [Category.assoc, Category.assoc, ← Category.assoc (endpoint k s), endpoint_factor,
          ← Category.assoc, Pi.lift_comp_π, Category.assoc, IsIso.inv_hom_id_assoc, fiberFactor,
          pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
          Category.id_comp, pullback.condition, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end Endpoints

end ProductCorrespondence

open ProductCorrespondence IntervalCorrespondence

/-- The product of correspondences with strict endpoints. -/
private abbrev piCorrespondence {C D : ι → SSet.{u}} (M : ∀ i, IntervalCorrespondence (C i) (D i))
    (hs : ∀ i, IsIso (M i).source) (ht : ∀ i, IsIso (M i).target) :
    IntervalCorrespondence (∏ᶜ C) (∏ᶜ D) where
  total := total fun i ↦ (M i).projection
  projection := projection fun i ↦ (M i).projection
  source := endpoint 0 fun i ↦ (M i).source
  target := endpoint 1 fun i ↦ (M i).target
  sourceEquivalence :=
    have := isIso_endpoint 0 (fun i ↦ (M i).source) hs
    SSet.categoricalEquivalences.of_isIso _
  targetEquivalence :=
    have := isIso_endpoint 1 (fun i ↦ (M i).target) ht
    SSet.categoricalEquivalences.of_isIso _

private theorem intervalFace_whiskerRight {K L : SSet.{u}} (f : K ⟶ L) (k : Fin 2) :
    intervalFace K k ≫ f ▷ (Δ[1] : SSet.{u}) = f ≫ intervalFace L k := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem intervalEdge_whiskerRight {K L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌) :
    intervalEdge x ≫ f ▷ (Δ[1] : SSet.{u}) = intervalEdge (f.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

section Cylinders

variable {C D : ι → SSet.{u}} {M : ∀ i, IntervalCorrespondence (C i) (D i)}
  {hs : ∀ i, IsIso (M i).source} {ht : ∀ i, IsIso (M i).target}

/-- Cylinders in the factors give a cylinder in the product correspondence. -/
private theorem exists_piCylinder {K : ι → SSet.{u}} {l r : ∀ i, K i ⟶ (M i).total}
    (F : ∀ i, (M i).Cylinder (l i) (r i)) {l' r' : ∏ᶜ K ⟶ (piCorrespondence M hs ht).total}
    (hl : ∀ i, l' ≫ factor _ i = Pi.π K i ≫ l i) (hr : ∀ i, r' ≫ factor _ i = Pi.π K i ≫ r i)
    (hl₀ : l' ≫ (piCorrespondence M hs ht).projection = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hr₁ : r' ≫ (piCorrespondence M hs ht).projection = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    ∃ G : (piCorrespondence M hs ht).Cylinder l' r', ∀ (x : (∏ᶜ K) _⦋0⦌) (i : ι),
      (intervalEdge x ≫ G.hom) ≫ factor _ i =
        intervalEdge ((Pi.π K i).app (op ⦋0⦌) x) ≫ (F i).hom := by
  let G : (∏ᶜ K) ⊗ (Δ[1] : SSet.{u}) ⟶ total fun i ↦ (M i).projection :=
    totalLift (snd _ _) (fun i ↦ (Pi.π K i) ▷ (Δ[1] : SSet.{u}) ≫ (F i).hom) fun i ↦ by
      rw [Category.assoc, (F i).over, CartesianMonoidalCategory.whiskerRight_snd]
  have hG (i : ι) : G ≫ factor _ i = (Pi.π K i) ▷ (Δ[1] : SSet.{u}) ≫ (F i).hom :=
    totalLift_factor _ _ _ i
  have hG' : G ≫ projection _ = snd _ _ := totalLift_projection _ _ _
  refine ⟨⟨G, hG', ?_, ?_⟩, fun x i ↦ ?_⟩
  · refine total_hom_ext (fun i ↦ ?_) ?_
    · rw [Category.assoc, hG, ← Category.assoc, intervalFace_whiskerRight, Category.assoc,
        (F i).atSource, hl]
    · rw [Category.assoc, hG', CartesianMonoidalCategory.lift_snd]
      exact hl₀.symm
  · refine total_hom_ext (fun i ↦ ?_) ?_
    · rw [Category.assoc, hG, ← Category.assoc, intervalFace_whiskerRight, Category.assoc,
        (F i).atTarget, hr]
    · rw [Category.assoc, hG', CartesianMonoidalCategory.lift_snd]
      exact hr₁.symm
  · rw [Category.assoc, hG, ← Category.assoc, intervalEdge_whiskerRight]

private theorem sourceInclusion_factor (i : ι) :
    (piCorrespondence M hs ht).sourceInclusion ≫ factor _ i = Pi.π C i ≫ (M i).sourceInclusion :=
  endpoint_factor _ _ i

private theorem targetInclusion_factor (i : ι) :
    (piCorrespondence M hs ht).targetInclusion ≫ factor _ i = Pi.π D i ≫ (M i).targetInclusion :=
  endpoint_factor _ _ i

private theorem sourceInclusion_projection {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

private theorem targetInclusion_projection {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    M.targetInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

end Cylinders

/-- **The product of a family of adjunctions is an adjunction.** The functors are the strict product
functors. The family may be empty. -/
theorem isQuasicategoryLeftAdjoint_piMap {C D : ι → SSet.{u}} {f : ∀ i, C i ⟶ D i}
    {g : ∀ i, D i ⟶ C i} (h : ∀ i, IsQuasicategoryLeftAdjoint (f i) (g i)) :
    IsQuasicategoryLeftAdjoint (Limits.Pi.map f) (Limits.Pi.map g) := by
  have hC (i : ι) : (C i).Quasicategory := by obtain ⟨M, -, -⟩ := h i; exact M.sourceQuasicategory
  have hD (i : ι) : (D i).Quasicategory := by obtain ⟨M, -, -⟩ := h i; exact M.targetQuasicategory
  let M (i : ι) := CartesianIntervalCorrespondence.correspondence (g i)
  choose F hF using fun i ↦ isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint (h i)
  choose G hG using fun i ↦ CartesianIntervalCorrespondence.isAssociatedRight (g i)
  let N := piCorrespondence M (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  have hs : IsIso N.source := isIso_endpoint 0 _ fun _ ↦ inferInstance
  have hcart : IsCartesianFibration N.projection := isCartesianFibration_projection fun i ↦
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence (g i)
  have hinner : InnerFibration N.projection := hcart.1
  have hl : N.IsAssociatedLeft (Limits.Pi.map f) := by
    obtain ⟨F', hF'⟩ := exists_piCylinder (hs := fun _ ↦ inferInstance)
      (ht := fun _ ↦ inferInstance) (l' := N.sourceInclusion)
      (r' := Limits.Pi.map f ≫ N.targetInclusion) F sourceInclusion_factor (fun i ↦ by
        rw [Category.assoc, targetInclusion_factor, ← Category.assoc, Limits.Pi.map_π,
          Category.assoc]) (sourceInclusion_projection N) (by
        rw [Category.assoc, targetInclusion_projection, SSet.comp_const])
    exact ⟨F', fun x ↦ isCocartesianEdge_projection fun i ↦ by rw [hF']; exact hF i _⟩
  have hr : N.IsAssociatedRight (Limits.Pi.map g) := by
    obtain ⟨G', hG'⟩ := exists_piCylinder (hs := fun _ ↦ inferInstance)
      (ht := fun _ ↦ inferInstance) (l' := Limits.Pi.map g ≫ N.sourceInclusion)
      (r' := N.targetInclusion) G (fun i ↦ by
        rw [Category.assoc, sourceInclusion_factor, ← Category.assoc, Limits.Pi.map_π,
          Category.assoc]) targetInclusion_factor (by
        rw [Category.assoc, sourceInclusion_projection, SSet.comp_const])
        (targetInclusion_projection N)
    exact ⟨G', fun x ↦ isCartesianEdge_projection fun i ↦ by rw [hG']; exact hG i _⟩
  exact ⟨{ toIntervalCorrespondence := N
           sourceQuasicategory := quasicategory_pi_of_factors hC
           targetQuasicategory := quasicategory_pi_of_factors hD
           cartesian := hcart
           cocartesian := N.isCocartesianFibration_of_associatedLeft hl }, hl, hr⟩

section FullyFaithful

variable {C : ι → SSet.{u}}

/-- The right mapping spaces of a product are the products of the right mapping spaces. The
projected endpoints are given up to an equality. -/
private def rightMappingSpacePiIso {x y : (∏ᶜ C) _⦋0⦌} {x' y' : ∀ i, (C i) _⦋0⦌}
    (hx : ∀ i, (Pi.π C i).app (op ⦋0⦌) x = x' i) (hy : ∀ i, (Pi.π C i).app (op ⦋0⦌) y = y' i) :
    rightMappingSpace x y ≅ ∏ᶜ fun i ↦ rightMappingSpace (x' i) (y' i) where
  hom := Pi.lift fun i ↦ rightMappingSpaceMapOfEq (Pi.π C i) (hx i) (hy i)
  inv := (rightMappingSpaceHomEquiv _ x y).symm
    ⟨Pi.lift fun i ↦ (rightMappingSpaceHomEquiv _ _ _ (Pi.π _ i)).val, by
      apply Pi.hom_ext
      intro i
      rw [Category.assoc, Pi.lift_comp_π]
      exact (rightMappingSpaceHomEquiv _ _ _
        (Pi.π (fun i ↦ rightMappingSpace (x' i) (y' i)) i)).property.1.trans (by
        rw [SSet.const_comp, hx]), by
      apply Pi.hom_ext
      intro i
      rw [Category.assoc, Pi.lift_comp_π]
      exact (rightMappingSpaceHomEquiv _ _ _
        (Pi.π (fun i ↦ rightMappingSpace (x' i) (y' i)) i)).property.2.trans (by
        rw [SSet.const_comp, hy])⟩
  hom_inv_id := by
    apply (rightMappingSpaceHomEquiv _ x y).injective
    apply Subtype.ext
    apply Pi.hom_ext
    intro i
    rw [rightMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc,
      Pi.lift_comp_π, ← rightMappingSpaceHomEquiv_naturality, Pi.lift_comp_π,
      ← rightMappingSpaceMapOfEq_homEquiv _ (hx i) (hy i), Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [Category.assoc, Pi.lift_comp_π, rightMappingSpaceMapOfEq_homEquiv, Equiv.apply_symm_apply,
      Pi.lift_comp_π, Category.id_comp]

end FullyFaithful

/-- **The product of a family of fully faithful functors is fully faithful.** -/
theorem isFullyFaithful_piMap {C D : ι → SSet.{u}} (hC : ∀ i, (C i).Quasicategory)
    (hD : ∀ i, (D i).Quasicategory) {f : ∀ i, C i ⟶ D i}
    (h : ∀ i, SimplicialMap.IsFullyFaithful (f i)) :
    SimplicialMap.IsFullyFaithful (Limits.Pi.map f) := by
  have := quasicategory_pi_of_factors hC
  have := quasicategory_pi_of_factors hD
  refine (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
    fun x y ↦ ?_
  have hπ (i : ι) (z : (∏ᶜ C) _⦋0⦌) :
      (Pi.π D i).app (op ⦋0⦌) ((Limits.Pi.map f).app (op ⦋0⦌) z) =
        (f i).app (op ⦋0⦌) ((Pi.π C i).app (op ⦋0⦌) z) :=
    ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π f i) (op ⦋0⦌)) z
  let a := rightMappingSpacePiIso (fun i ↦ (rfl : (Pi.π C i).app (op ⦋0⦌) x = _)) (fun i ↦
    (rfl : (Pi.π C i).app (op ⦋0⦌) y = _))
  let b := rightMappingSpacePiIso (fun i ↦ hπ i x) (fun i ↦ hπ i y)
  let m := Limits.Pi.map fun i ↦ rightMappingSpaceMap (f i) ((Pi.π C i).app (op ⦋0⦌) x)
    ((Pi.π C i).app (op ⦋0⦌) y)
  have hm : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse m :=
    hasSimplicialHomotopyInverse_piMap _ fun i ↦
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
        (h i) _ _
  have w : rightMappingSpaceMap (Limits.Pi.map f) x y ≫ b.hom = a.hom ≫ m := by
    apply Pi.hom_ext
    intro i
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    simp only [a, b, m, rightMappingSpacePiIso, Category.assoc, Pi.lift_comp_π, Limits.Pi.map_π,
      Pi.lift_comp_π_assoc]
    rw [rightMappingSpaceMapOfEq_homEquiv, ← Category.id_comp (rightMappingSpaceMap _ x y),
      rightMappingSpaceMap_homEquiv, rightMappingSpaceMap_homEquiv,
      ← Category.id_comp (rightMappingSpaceMapOfEq _ _ _), rightMappingSpaceMapOfEq_homEquiv,
      Category.assoc, Category.assoc, Limits.Pi.map_π]
  have hKC (i : ι) := rightMappingSpace_kanComplex ((Pi.π C i).app (op ⦋0⦌) x)
    ((Pi.π C i).app (op ⦋0⦌) y)
  have hKD (i : ι) := rightMappingSpace_kanComplex
    ((f i).app (op ⦋0⦌) ((Pi.π C i).app (op ⦋0⦌) x))
    ((f i).app (op ⦋0⦌) ((Pi.π C i).app (op ⦋0⦌) y))
  have := rightMappingSpace_kanComplex x y
  have := rightMappingSpace_kanComplex ((Limits.Pi.map f).app (op ⦋0⦌) x)
    ((Limits.Pi.map f).app (op ⦋0⦌) y)
  have := LeanFormalizations.Quasicategories.kanComplex_pi _ hKC
  have := LeanFormalizations.Quasicategories.kanComplex_pi _ hKD
  refine LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square
    m (rightMappingSpaceMap (Limits.Pi.map f) x y) a.inv b.inv ?_ hm
  rw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]

section Projections

/-- An initial object is a left adjoint of the functor to the point. -/
theorem isQuasicategoryLeftAdjoint_const_of_isInitial {X : SSet.{u}} [X.Quasicategory]
    {x : X _⦋0⦌} (hx : IsInitial X x) :
    IsQuasicategoryLeftAdjoint (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
      (stdSimplex.isTerminalObj₀.from X) := by
  have : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  refine isQuasicategoryLeftAdjoint_of_fiberInitialSection
    (MarkedSSet.isCartesianFibration_toPoint X) _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun v ↦ ?_
  let p := stdSimplex.isTerminalObj₀.from X
  let b := p.app (op ⦋0⦌) x
  let e : X ≅ pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :=
    ⟨pullback.lift (𝟙 X) p (stdSimplex.isTerminalObj₀.hom_ext _ _), pullback.fst _ _,
      pullback.lift_fst _ _ _, by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have he : e.hom.app (op ⦋0⦌) x = strictFiberVertex p x rfl := by
    have h : SSet.const x ≫ e.hom = pullback.lift (SSet.const x) (𝟙 _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [strictFiberVertex, ← h, SSet.const_comp, SSet.yonedaEquiv_const]
  have hv : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌) v = x := by
    simp [SimplexCategory.const_eq_id]
  rw [hv]
  refine (isFiberInitial_iff p (x := x) rfl).2 ?_
  rw [← he]
  exact (isInitial_iff_of_iso e x).1 hx

/-- **A final object is a right adjoint of the functor to the point.** -/
theorem isQuasicategoryLeftAdjoint_const_of_isFinal {X : SSet.{u}} [X.Quasicategory]
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    IsQuasicategoryLeftAdjoint (stdSimplex.isTerminalObj₀.from X)
      (SSet.const t : (Δ[0] : SSet.{u}) ⟶ X) := by
  have : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  have h := (isQuasicategoryLeftAdjoint_const_of_isInitial ((isFinal_iff_isInitial_op t).1 ht)).op
  let b : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}).op := (stdSimplex.opIso ⦋0⦌).symm
  refine h.of_endpointIso (ssetOpOpIso X) b ?_ ?_
  · rw [← cancel_mono b.inv]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [LeanFormalizations.Quasicategories.op_const, SSet.comp_const, SSet.const_comp]
    rfl

variable {X : ι → SSet.{u}}

/-- The functor `Xᵢ → ∏ Xⱼ` with component `i` the identity and the other components constant at
the vertices `tⱼ`. -/
@[expose] def factorInclusion (t : ∀ j, X j _⦋0⦌) (i : ι) : X i ⟶ ∏ᶜ X :=
  open Classical in
  Pi.lift fun j ↦ if h : i = j then eqToHom (congrArg X h) else SSet.const (t j)

@[reassoc (attr := simp)]
theorem factorInclusion_π_self (t : ∀ j, X j _⦋0⦌) (i : ι) :
    factorInclusion t i ≫ Pi.π X i = 𝟙 (X i) := by
  simp [factorInclusion]

theorem factorInclusion_π_of_ne (t : ∀ j, X j _⦋0⦌) {i j : ι} (h : i ≠ j) :
    factorInclusion t i ≫ Pi.π X j = SSet.const (t j) := by
  simp [factorInclusion, h]

/-- **The projection from a product of quasicategories with final objects has a right adjoint.** It
sends an object of `Xᵢ` to the family with this object in place `i` and final objects elsewhere. -/
theorem isQuasicategoryLeftAdjoint_π (hX : ∀ j, (X j).Quasicategory) {t : ∀ j, X j _⦋0⦌}
    (ht : ∀ j, IsFinal (X j) (t j)) (i : ι) :
    IsQuasicategoryLeftAdjoint (Pi.π X i) (factorInclusion t i) := by
  classical
  have := quasicategory_pi_of_factors hX
  -- Replace every factor except `Xᵢ` by a point.
  have key (j : ι) : ∃ (Y : SSet.{u}) (f : X j ⟶ Y) (g : Y ⟶ X j) (r : X i ⟶ Y),
      IsQuasicategoryLeftAdjoint f g ∧ r ≫ g = factorInclusion t i ≫ Pi.π X j ∧
        (∀ h : i = j, IsIso r ∧ eqToHom (congrArg X h) ≫ f = r) ∧
          (i ≠ j → Nonempty (Limits.IsTerminal Y)) := by
    by_cases h : i = j
    · subst h
      exact ⟨X i, 𝟙 _, 𝟙 _, 𝟙 _, isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [Category.comp_id]; exact .refl _) (by rw [Category.comp_id]; exact .refl _),
        by simp,
        fun _ ↦ ⟨inferInstance, by simp⟩, fun h ↦ (h rfl).elim⟩
    · exact ⟨Δ[0], stdSimplex.isTerminalObj₀.from _, SSet.const (t j),
        stdSimplex.isTerminalObj₀.from _, isQuasicategoryLeftAdjoint_const_of_isFinal (ht j), by
          rw [factorInclusion_π_of_ne t h, SSet.comp_const], fun h' ↦ (h h').elim,
        fun _ ↦ ⟨stdSimplex.isTerminalObj₀⟩⟩
  choose Y f g r hAdj hg hr hY using key
  have hi : IsIso (r i) := (hr i rfl).1
  let b : X i ≅ ∏ᶜ Y := ⟨Pi.lift r, Pi.π Y i ≫ inv (r i), by simp, by
    apply Pi.hom_ext
    intro j
    by_cases h : i = j
    · subst h
      simp
    · exact (hY j h).some.hom_ext _ _⟩
  refine (isQuasicategoryLeftAdjoint_piMap hAdj).of_endpointIso (Iso.refl _) b ?_ ?_
  · apply Pi.hom_ext
    intro j
    by_cases h : i = j
    · subst h
      simp [b, ← (hr i rfl).2]
    · exact (hY j h).some.hom_ext _ _
  · apply Pi.hom_ext
    intro j
    simp [b, hg]

end Projections

end

end HigherToposTheory
