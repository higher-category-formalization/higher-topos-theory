module

public import HigherToposTheory.Chapter7.SmallProObjects
public import Examples.ModTwoPushoutParity
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.EffectiveIdempotents
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.OpenSubsetSlices

/-!
# Finite limits do not imply idempotent completeness

HTT Remark 7.1.6.2 says that every functor from a small ∞-category `C` with finite limits to the
∞-category of spaces is accessible. By HTT Definition 5.4.2.5 the source of an accessible functor
is an accessible ∞-category, and a small ∞-category is accessible only if it is idempotent
complete. This file gives a `C` with finite limits which is not idempotent complete, so that no
functor `C ⟶ spaces` is accessible (`exists_finiteLimits_forall_not_isSmallKappaContinuous`).

Let `D` be the full subcategory of `spaces` on the spaces whose total mod 2 cohomology has finite
even dimension. By the Mayer–Vietoris sequence it is closed under pushouts, and it contains the
empty space. It contains the two-point space but not its retract, the point. The witness is
`C = D.op`.

The objects of `D` are the spaces of a universe `u`, so `C` is small for the next universe.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### General facts -/

private theorem isInitial_fullSubcategory {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌)
    (hx : LeanFormalizations.Quasicategories.IsInitial C x.val) :
    LeanFormalizations.Quasicategories.IsInitial (fullSubcategory C P : SSet.{u}) x := by
  refine (isInitial_iff_isWeaklyContractible_leftMappingSpace x).2 fun y ↦ ?_
  have h := (isInitial_iff_isWeaklyContractible_leftMappingSpace x.val).1 hx y.val
  rw [ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace] at h ⊢
  have := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory C P).ι x y))).2 h

private theorem isIdempotentComplete_of_op {C : SSet.{u}} (hC : IsIdempotentComplete C.op) :
    IsIdempotentComplete C := by
  intro F
  obtain ⟨H, hH⟩ := hC (idemOppositeIso.{u}.inv ≫ SSet.opFunctor.map F)
  obtain ⟨G, hG⟩ := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective
    (idemPlusOppositeIso.{u}.hom ≫ H)
  refine ⟨G, SSet.opEquivalence.functor.map_injective ?_⟩
  change SSet.opFunctor.map (idemToIdemPlus ≫ G) = SSet.opFunctor.map F
  change SSet.opFunctor.map G = idemPlusOppositeIso.{u}.hom ≫ H at hG
  rw [SSet.opFunctor.map_comp, hG, ← Category.assoc, idemOppositeIso_inclusion, Category.assoc,
    hH, Iso.hom_inv_id_assoc]

private theorem isIdempotentComplete_of_iso {C D : SSet.{u}} (e : C ≅ D)
    (hC : IsIdempotentComplete C) : IsIdempotentComplete D := by
  intro F
  obtain ⟨G, hG⟩ := hC (F ≫ e.inv)
  exact ⟨G ≫ e.hom, by rw [← Category.assoc, hG, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

private theorem nonempty_iso_of_strongRetractionDiagram {C : SSet.{u}} [C.Quasicategory]
    {R S : StrongRetractionDiagram C} (h : idemToIdemPlus ≫ R = idemToIdemPlus ≫ S) :
    Nonempty (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)) ≅
      HomotopyCategory.mk (S.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y))) := by
  have key (T : StrongRetractionDiagram C) :
      colimitConeApex (K := (Idem : SSet.{u})) (strongRetractionCone ≫ T) =
      T.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y) := by
    rw [colimitConeApex, ← Category.assoc, strongRetractionCone_inr, SSet.const_comp,
      SSet.yonedaEquiv_const]
  have := nonempty_iso_colimitConeApex (isColimitDiagram_strongRetractionCone R)
    (isColimitDiagram_strongRetractionCone S) (by
      change simplicialJoinInl _ _ ≫ strongRetractionCone ≫ R =
        simplicialJoinInl _ _ ≫ strongRetractionCone ≫ S
      rw [strongRetractionCone_inl_assoc, strongRetractionCone_inl_assoc, h])
  obtain ⟨e⟩ := this
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (key R)).symm ≪≫ e ≪≫
    eqToIso (congrArg HomotopyCategory.mk (key S))⟩

private theorem admitsFiniteColimits_of_iso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (hC : AdmitsFiniteColimits C) : AdmitsFiniteColimits D := by
  intro K _ p
  obtain ⟨q, hq, hcol⟩ := hC K (p ≫ e.inv)
  refine ⟨q ≫ e.hom, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom).categoricalEquivalences q).2 hcol⟩
  rw [← Category.assoc, hq, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The leg of a cone at a vertex `k` of its shape. -/
private theorem nonempty_coneLeg {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) (k : K _⦋0⦌) :
    Nonempty (C.Edge ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)
      (colimitConeApex (K := K) c)) := by
  let l : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K := (simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map
      (Prod.mkHom (SSet.const (X := (Δ[0] : SSet.{u})) k) (𝟙 (Δ[0] : SSet.{u})))
  have h₁ : stdSimplex.δ (1 : Fin 2) =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
    rw [HigherToposTheory.simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (by decide)
  have h₀ : stdSimplex.δ (0 : Fin 2) =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
    rw [HigherToposTheory.simplicialJoinStdIso_inr]
    exact congrArg stdSimplex.map (by decide)
  have hs : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const k ≫ simplicialRightConeDiagram.app K := by
    rw [h₁, Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInl_naturality]
    rfl
  have ht : stdSimplex.δ (0 : Fin 2) ≫ l = simplicialRightConePoint.app K := by
    rw [h₀, Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInr_naturality, Category.id_comp]
    rfl
  exact ⟨Edge.mk (yonedaEquiv (l ≫ c))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hs, Category.assoc,
      SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ht]; rfl)⟩

/-! ### The parity of small spaces -/

namespace ModTwoParity

/-- The empty space has even cohomology. -/
theorem hasSpaceParity_of_isEmpty {y : spaces.{u} _⦋0⦌}
    (h : IsEmpty ((spaces.vertexEquiv y).obj _⦋0⦌)) : HasSpaceParity y 0 :=
  hasCohomologyParity_of_isEmpty fun n ↦ ⟨fun x ↦ h.false
    ((spaces.vertexEquiv y).obj.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x.down)⟩

/-- The point has odd cohomology. -/
theorem hasSpaceParity_point : HasSpaceParity (spaces.ofKan onePointSpace.{u}) 1 := by
  rw [HasSpaceParity, spaces.vertexEquiv_ofKan]
  have (n : SimplexCategoryᵒᵖ) :
      Unique (((SSet.uliftFunctor.{u + 1, u}).obj onePointSpace.{u}.obj).obj n) :=
    { default := ⟨PUnit.unit⟩, uniq := fun _ ↦ rfl }
  let e : (SSet.uliftFunctor.{u + 1, u}).obj onePointSpace.{u}.obj ≅ Δ[0] :=
    (Functor.isTerminal fun n ↦ (Types.isTerminalEquivUnique _).symm (this n)).uniqueUpToIso
      stdSimplex.isTerminalObj₀
  exact (hasCohomologyParity_iff_of_iso e 1).1 hasCohomologyParity_point

/-- The empty space, as an object of `spaces`. -/
private theorem exists_isEmpty_space :
    ∃ x : spaces.{u} _⦋0⦌, IsEmpty ((spaces.vertexEquiv x).obj _⦋0⦌) := by
  refine ⟨spaces.ofKan (KanCat.of ((SimplicialObject.const (Type u)).obj PEmpty)), ?_⟩
  rw [spaces.vertexEquiv_ofKan]
  exact inferInstanceAs (IsEmpty PEmpty)

/-- The spaces whose total mod 2 cohomology has finite even dimension. -/
@[expose] def evenSpaces : ObjectProperty spaces.{u}.HomotopyCategory :=
  fun x ↦ HasSpaceParity (HomotopyCategory.objEquiv x) 0

/-- The spaces of even cohomology contain the empty space and are closed under pushouts, so they
form an ∞-category with finite colimits. -/
theorem admitsFiniteColimits_evenSpaces :
    AdmitsFiniteColimits (fullSubcategory spaces.{u} evenSpaces : SSet.{u + 1}) := by
  refine (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).2 ⟨?_, fun p ↦ ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : spaces.{u} _⦋0⦌, IsEmpty ((spaces.vertexEquiv x).obj _⦋0⦌) :=
      exists_isEmpty_space
    exact ⟨⟨x, (mem_fullSubcategory_obj_zero _ _).2 (hasSpaceParity_of_isEmpty hx)⟩,
      isInitial_fullSubcategory _ _ ((isInitial_spaces_iff_isEmpty x).2 hx)⟩
  · let i := (fullSubcategory spaces.{u} evenSpaces).ι
    have := small_pushoutShape.{u}
    obtain ⟨q, hqp, hq⟩ := exists_colimitDiagram_spaces (p ≫ i)
    have hv (t : (Δ[0] : SSet.{u + 1}) ⟶ (Λ[2, 0] : SSet.{u + 1})) :
        HasSpaceParity (yonedaEquiv (t ≫ p ≫ i)) 0 :=
      (mem_fullSubcategory_obj_zero evenSpaces _).1 (yonedaEquiv (t ≫ p)).property
    have hapex : HasSpaceParity (colimitConeApex (K := (Λ[2, 0] : SSet.{u + 1})) q) 0 := by
      simpa only [add_zero] using hasSpaceParity_colimitConeApex hqp hq
        (hv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁)) (hv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂))
        (hv (stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁))
    have hrange : Subcomplex.range q ≤ fullSubcategory spaces.{u} evenSpaces := by
      apply simplicialJoin_range_le_fullSubcategory
      · change Subcomplex.range (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ q) ≤ _
        rw [hqp]
        rintro n _ ⟨x, rfl⟩
        exact (p.app n x).property
      · apply range_le_fullSubcategory_of_vertices
        intro v
        have hv' : v = yonedaEquiv (𝟙 _) :=
          stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        rw [hv']
        exact hapex
    have hl : Subcomplex.lift q hrange ≫ i = q := Subcomplex.lift_ι _ _
    refine ⟨Subcomplex.lift q hrange, (cancel_mono i).1 ?_,
      isColimitDiagram_of_fullSubcategory _ _ (hl.symm ▸ hq)⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans hqp)

/-- The point is a retract of a space of even cohomology: the pushout of two points along the empty
space, which is a space with two points. -/
theorem exists_evenSpace_retract : ∃ (W : spaces.{u} _⦋0⦌),
    HasSpaceParity W 0 ∧
      Nonempty (Retract (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}))
        (HomotopyCategory.mk W)) := by
  have := small_pushoutShape.{u}
  obtain ⟨x, hx⟩ := exists_isEmpty_space.{u}
  obtain ⟨a, ha₁, ha₀⟩ := isFinal_onePointSpace.{u}.exists_hom x
  let g : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := yonedaEquiv.symm a
  let d : (Λ[2, 0] : SSet.{u + 1}) ⟶ spaces.{u} := horn₂₀.isPushout.desc g g rfl
  have hd₁ : horn₂₀.ι₀₁ ≫ d = g := horn₂₀.isPushout.inl_desc _ _ _
  have hd₂ : horn₂₀.ι₀₂ ≫ d = g := horn₂₀.isPushout.inr_desc _ _ _
  obtain ⟨q, hqd, hq⟩ := exists_colimitDiagram_spaces d
  have hsrc : yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g) = x := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ha₁]
  have htgt : yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g) = spaces.ofKan onePointSpace.{u} := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ha₀]
  refine ⟨colimitConeApex (K := (Λ[2, 0] : SSet.{u + 1})) q, ?_, ?_⟩
  · have h := hasSpaceParity_colimitConeApex hqd hq (a := 1) (b := 1) (c := 0)
      (by rw [hd₁, htgt]; exact hasSpaceParity_point)
      (by rw [hd₂, htgt]; exact hasSpaceParity_point)
      (by rw [hd₁, hsrc]; exact hasSpaceParity_of_isEmpty hx)
    rwa [show (1 : ZMod 2) + 1 + 0 = 0 by decide] at h
  · obtain ⟨l⟩ := nonempty_coneLeg q (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁))
    have hl : (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ q).app (op ⦋0⦌)
        (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁)) =
          spaces.ofKan onePointSpace.{u} := by
      rw [hqd, ← SSet.yonedaEquiv_comp, Category.assoc, hd₁, htgt]
    obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      isFinal_onePointSpace.{u}).isTerminal_homotopyCategory
    exact ⟨{ i := eqToHom (congrArg HomotopyCategory.mk hl).symm ≫ HomotopyCategory.homMk l
             r := t.from _
             retract := t.hom_ext _ _ }⟩

/-- The ∞-category of spaces of even cohomology is not idempotent complete. The idempotent of the
two-point space which splits off a point has no splitting there, since a point is odd. -/
theorem not_isIdempotentComplete_evenSpaces :
    ¬ IsIdempotentComplete (fullSubcategory spaces.{u} evenSpaces : SSet.{u + 1}) := by
  intro h
  obtain ⟨W, hW, ⟨R⟩⟩ := exists_evenSpace_retract.{u}
  obtain ⟨f, hy, hx, -, -⟩ := exists_weakRetractionDiagram_of_retract R
  obtain ⟨S, hS⟩ := exists_strongRetractionDiagram_extending f
  let i := (fullSubcategory spaces.{u} evenSpaces).ι
  have hSX : S.app (op ⦋0⦌) (nerveVertex WalkingRetract.X) = W := by
    rw [← hx, ← hS]
    rfl
  have hSY : S.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y) = spaces.ofKan onePointSpace.{u} := by
    rw [← hy, ← hS]
    rfl
  have hr : Subcomplex.range (idemToIdemPlus ≫ S) ≤ fullSubcategory spaces.{u} evenSpaces := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨a, rfl⟩ := nerveVertex_surjective v
    change HasSpaceParity (S.app (op ⦋0⦌) (nerveVertex WalkingRetract.X)) 0
    rwa [hSX]
  obtain ⟨G, hG⟩ := h (Subcomplex.lift (idemToIdemPlus ≫ S) hr)
  obtain ⟨e⟩ := nonempty_iso_of_strongRetractionDiagram (R := S) (S := G ≫ i) (by
    rw [← Category.assoc, hG]
    exact (Subcomplex.lift_ι _ _).symm)
  rw [hSY] at e
  have h₁ := hasSpaceParity_point.{u}.of_iso e
  have h₀ : HasSpaceParity ((G ≫ i).app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)) 0 :=
    (mem_fullSubcategory_obj_zero evenSpaces _).1
      (G.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).property
  exact one_ne_zero (HasCohomologyParity.unique h₁ h₀)

end ModTwoParity

/-- **The first assertion of HTT Remark 7.1.6.2 fails without idempotent completeness.** There is a
small ∞-category `C` with finite limits such that no functor `C ⟶ spaces` is accessible: for no
cardinal `τ` it is `τ`-continuous in the sense of HTT Definition 5.3.4.5. -/
theorem exists_finiteLimits_forall_not_isSmallKappaContinuous :
    ∃ (C : SSet.{u + 1}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
      ¬ IsIdempotentComplete C ∧
      ∀ (f : (SSet.uliftFunctor.{u + 2, u + 1}).obj C ⟶ spaces.{u + 1}) (τ : Cardinal.{u + 1}),
        ¬ IsSmallKappaContinuous.{u + 2, u + 1, u + 1} f τ := by
  let D : SSet.{u + 1} := fullSubcategory spaces.{u} ModTwoParity.evenSpaces
  have hD : ¬ IsIdempotentComplete D.op := fun h ↦
    ModTwoParity.not_isIdempotentComplete_evenSpaces (isIdempotentComplete_of_op h)
  have hq : D.op.Quasicategory := quasicategory_op
  refine ⟨D.op, hq, ?_, hD, fun f τ h ↦
    hD ((exists_isSmallKappaContinuous_spaces_iff_isIdempotentComplete f).1 ⟨τ, h⟩)⟩
  have hq' : D.op.op.Quasicategory := quasicategory_op
  exact admitsFiniteColimits_of_iso (C := D) (SSet.opFunctorCompOpFunctorIso.app D).symm
    ModTwoParity.admitsFiniteColimits_evenSpaces

end

end HigherToposTheory
