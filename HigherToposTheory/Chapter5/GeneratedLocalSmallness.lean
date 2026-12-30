module

public import HigherToposTheory.Chapter5.LeftKanExtensionComparison
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter5.CompactSpacesCardinalSmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability

/-!
# Local smallness of ∞-categories generated under small colimits

Let `C : SSet.{u + 1}` be an ∞-category and let `y` be an object of `C`. The objects `x` with
essentially `u`-small mapping space `Map(x, y)` are stable under `u`-small colimits, because
`Map(-, y)` carries a colimit to a limit
(`isEssentiallySmallSpace_rightMappingSpace_colimitConeApex`). So if `C` is generated under small
colimits by the values of a functor `j : S ⟶ C`, and all mapping spaces out of these values are
essentially small, then `C` is locally small
(`IsGeneratedUnderColimits.isLocallySmallQuasicategory`).

It is not enough that the mapping spaces between the values of `j` are essentially small.

Mapping spaces are the right mapping spaces `Hom^R` of
[HTT §1.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=45), and essential smallness is
that of HTT §5.4.1 (April 9, 2017).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (oppositeUnderJoinSimplexIso oppositeUnderJoinSimplexIso_free toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-- An essentially `u`-small Kan complex is essentially `σ`-small for a regular cardinal `σ`. -/
private theorem exists_isEssentiallyCardinalSmallSpace {Z : SSet.{u + 1}} [Z.KanComplex]
    (hZ : IsEssentiallySmallSpace.{u} Z) : ∃ σ : Cardinal.{u}, ∀ τ : Cardinal.{u}, σ ≤ τ →
      τ.IsRegular → IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
        (spaces.ofKan ⟨Z, inferInstance⟩) := by
  obtain ⟨K, _, _, f, hf⟩ := hZ
  obtain ⟨σ, -, -, hKσ⟩ := exists_isKappaSmall_of_small K
  have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf
  exact ⟨σ, fun τ hστ hτ ↦ (isEssentiallyCardinalSmallSpace_ofKan_iff hτ).2
    ⟨⟨K, inferInstance⟩, lt_of_lt_of_le hKσ (Cardinal.lift_le.2 hστ),
      ⟨asIso (toKanHomotopyCategory.map f)⟩⟩⟩

/-- Essential smallness of a vertex of the ∞-category of large spaces is invariant under isomorphism
in the homotopy category. -/
theorem isEssentiallySmallSpace_vertexEquiv_of_iso {a b : spaces.{u + 1} _⦋0⦌}
    (e : HomotopyCategory.mk a ≅ HomotopyCategory.mk b)
    (h : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv a).obj) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv b).obj := by
  let : (spaces.vertexEquiv a).obj.KanComplex := (spaces.vertexEquiv a).property
  let : (spaces.vertexEquiv b).obj.KanComplex := (spaces.vertexEquiv b).property
  obtain ⟨σ, hσ⟩ := exists_isEssentiallyCardinalSmallSpace h
  have hτ : (Order.succ (max Cardinal.aleph0 σ)).IsRegular :=
    Cardinal.isRegular_succ (le_max_left _ _)
  have ha := hσ _ ((le_max_right _ _).trans (Order.le_succ _)) hτ
  have hb : IsEssentiallyCardinalSmallSpace.{u + 1, u} (Order.succ (max Cardinal.aleph0 σ))
      (spaces.ofKan ⟨(spaces.vertexEquiv b).obj, inferInstance⟩) := by
    have := IsEssentiallyCardinalSmallSpace.of_iso
      ((congrArg _ (spaces.vertexEquiv.symm_apply_apply a)).mp ha) e.symm
    exact (congrArg _ (spaces.vertexEquiv.symm_apply_apply b)).mpr this
  exact isEssentiallySmallSpace_of_isKappaSmall_kanModel hτ
    ((isEssentiallyCardinalSmallSpace_ofKan_iff hτ).1 hb)

/-- The mapping space of `Cᵒᵖ` from `y` to `x` is essentially small if and only if the mapping space
of `C` from `x` to `y` is. -/
theorem isEssentiallySmallSpace_rightMappingSpace_op_iff (x y : C _⦋0⦌) :
    IsEssentiallySmallSpace.{u}
        (rightMappingSpace (C := C.op) (opObjEquiv.symm y) (opObjEquiv.symm x)) ↔
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (C := C.op) (opObjEquiv.symm y) (opObjEquiv.symm x)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have key (τ : Cardinal.{u}) (hτ : τ.IsRegular) :=
    isEssentiallyCardinalSmallSpace_rightMappingSpace_op_iff hτ x y
  constructor <;> intro h <;> obtain ⟨σ, hσ⟩ := exists_isEssentiallyCardinalSmallSpace h
  all_goals
    have hτ : (Order.succ (max Cardinal.aleph0 σ)).IsRegular :=
      Cardinal.isRegular_succ (le_max_left _ _)
    have h' := hσ _ ((le_max_right _ _).trans (Order.le_succ _)) hτ
  · exact isEssentiallySmallSpace_of_isKappaSmall_kanModel hτ
      ((isEssentiallyCardinalSmallSpace_ofKan_iff hτ).1 ((key _ hτ).1 h'))
  · exact isEssentiallySmallSpace_of_isKappaSmall_kanModel hτ
      ((isEssentiallyCardinalSmallSpace_ofKan_iff hτ).1 ((key _ hτ).2 h'))

omit [C.Quasicategory] in
/-- The apex of the opposite of a cone. -/
private theorem oppositeCoconeDiagram_apex {K : SSet.{u + 1}} (c : simplicialRightCone K ⟶ C) :
    (oppositeCoconeDiagram c).app (op ⦋0⦌) (simplicialLeftConeVertex K.op) =
      opObjEquiv.symm (colimitConeApex c) := by
  have h₁ := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
    (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
  have h₂ := congrArg ((SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ ·) h₁
  rw [← Category.assoc, Iso.inv_hom_id_assoc] at h₂
  have hpt : simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram c =
      (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
        opFunctor.map (SSet.const (colimitConeApex c) : (Δ[0] : SSet.{u + 1}) ⟶ C) := by
    have hc : simplicialRightConePoint.app K ≫ c = SSet.const (colimitConeApex c) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    rw [← hc]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫
      ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map c) = _
    rw [← Category.assoc, ← h₂, Category.assoc]
    exact congrArg ((SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ ·) (opFunctor.map_comp _ _).symm
  have hop : (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
      opFunctor.map (SSet.const (colimitConeApex c) : (Δ[0] : SSet.{u + 1}) ⟶ C) =
        SSet.const (opObjEquiv.symm (colimitConeApex c)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change opObjEquiv.symm ((SSet.const (colimitConeApex c) : (Δ[0] : SSet.{u + 1}) ⟶ C).app
      (op ⦋0⦌) _) = _
    simp [SSet.const_app]
  exact (congrArg SSet.yonedaEquiv (hpt.trans hop)).trans (SSet.yonedaEquiv_const _)

/-- Let `c` be a colimit cone in `C` with small index, and let `y` be an object of `C`. If the
mapping spaces to `y` out of the objects of the diagram are essentially small, then so is the
mapping space to `y` out of the colimit. -/
theorem isEssentiallySmallSpace_rightMappingSpace_colimitConeApex {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c)
    (y : C _⦋0⦌)
    (h : ∀ k, IsEssentiallySmallSpace.{u}
      (rightMappingSpace ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) y)) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace (colimitConeApex c) y) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have (x y : C _⦋0⦌) : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  obtain ⟨κ, hκ, -, hK⟩ := exists_isKappaSmall_of_small K
  choose σ hσ using fun k ↦ exists_isEssentiallyCardinalSmallSpace (h k)
  -- One cardinal `τ` which works for all objects of the diagram and is sharply above `κ`.
  have : Small.{u} (K _⦋0⦌) := inferInstance
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ (⨆ s, σ ((equivShrink.{u} (K _⦋0⦌)).symm s)))
  have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμτ : μ < τ := (Cardinal.cantor μ).trans (Order.lt_succ _)
  have hτ : τ.IsRegular := Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
  have hκτ : HasSharpCardinalBound κ τ :=
    hasSharpCardinalBound_succ_two_pow ((le_max_left _ _).trans (le_max_right _ _)) hμ
  have hστ (k) : σ k ≤ τ := by
    refine le_trans ?_ ((le_max_right _ _).trans ((le_max_right _ _).trans hμτ.le))
    have := le_ciSup (Cardinal.bddAbove_of_small (s := Set.range fun s ↦
      σ ((equivShrink.{u} (K _⦋0⦌)).symm s))) (equivShrink.{u} (K _⦋0⦌) k)
    rwa [Equiv.symm_apply_apply] at this
  -- The opposite of `c` is a limit cone in `Cᵒᵖ`.
  have hlim := isEssentiallyCardinalSmallSpace_rightMappingSpace_of_isLimitDiagram hκ hτ
    (hμ.trans_lt hμτ) hκτ ((isKappaSmall_op_iff K κ).2 hK) (oppositeCoconeDiagram c)
    ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc) (opObjEquiv.symm y) fun k ↦ by
      have hk : (simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram c).app (op ⦋0⦌) k =
          opObjEquiv.symm ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (opObjEquiv k)) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (oppositeCoconeDiagram_restrict c) (op ⦋0⦌)) k
      rw [hk]
      exact (isEssentiallyCardinalSmallSpace_rightMappingSpace_op_iff hτ _ _).2
        (hσ _ τ (hστ _) hτ)
  have hlim' : IsEssentiallyCardinalSmallSpace.{u + 1, u} τ (spaces.ofKan
      ⟨rightMappingSpace (C := C.op) (opObjEquiv.symm y) (opObjEquiv.symm (colimitConeApex c)),
        rightMappingSpace_kanComplex _ _⟩) := by
    exact (congrArg (fun z ↦ IsEssentiallyCardinalSmallSpace.{u + 1, u} τ (spaces.ofKan
      ⟨rightMappingSpace (C := C.op) (opObjEquiv.symm y) z, rightMappingSpace_kanComplex _ _⟩))
        (oppositeCoconeDiagram_apex c)).mp hlim
  exact isEssentiallySmallSpace_of_isKappaSmall_kanModel hτ
    ((isEssentiallyCardinalSmallSpace_ofKan_iff hτ).1
      ((isEssentiallyCardinalSmallSpace_rightMappingSpace_op_iff hτ _ _).1 hlim'))

/-- Suppose that `C` is generated under small colimits by the values of `j : S ⟶ C`. If all mapping
spaces out of the values of `j` are essentially small, then `C` is locally small. -/
theorem IsGeneratedUnderColimits.isLocallySmallQuasicategory {S : SSet.{u + 1}} {j : S ⟶ C}
    (hj : IsGeneratedUnderColimits (fun K ↦ FunctorToTypes.Small.{u} K) j)
    (h : ∀ s y, IsEssentiallySmallSpace.{u} (rightMappingSpace (j.app (op ⦋0⦌) s) y)) :
    IsLocallySmallQuasicategory.{u, u + 1} C := fun x ↦
  hj (fun x ↦ ∀ y, IsEssentiallySmallSpace.{u} (rightMappingSpace (HomotopyCategory.objEquiv x) y))
    h (fun K (_ : FunctorToTypes.Small.{u} K) _ hq hk y ↦
      isEssentiallySmallSpace_rightMappingSpace_colimitConeApex hq y fun k ↦ hk k y)
    (HomotopyCategory.mk x)

end

end HigherToposTheory
