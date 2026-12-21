module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter3.MarkedSliceAdjunctions

import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# The minimal-marking Quillen comparison

HTT Proposition 3.1.5.3 (April 9, 2017 edition, printed pp. 165–166).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra Limits MorphismProperty
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

variable {S : SSet.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem cartesianEquivalence_flatOver_of_mono {X Y : Over S}
    (f : X ⟶ Y) [Mono f.left] (hf : categoricalEquivalences f.left) :
    IsCartesianEquivalence ((flatOver S).map f) := by
  intro Z p hp
  let E := MarkedSSetOver.mk (natural p hp) p
  let X' := (flatOver S).obj X
  let Y' := (flatOver S).obj Y
  let g := (flatOver S).map f
  let r := flatMapOverPrecomp g E
  have hr : (monomorphisms SSet.{u}).rlp r := by
    intro A B i hi
    let : Mono i := hi
    constructor
    intro a b sq
    let α := flatMapOverEquiv A Y' E a
    let β := flatMapOverEquiv B X' E b
    let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i f.left
    let T := flatPushoutObjObj t
    have hComm : (flat.map i ▷ X'.left) ≫ β.val =
        (flat.obj A ◁ g.left) ≫ α.val := by
      rw [← flatMapOverEquiv_comp_parameter, ← flatMapOverEquiv_comp_precomp, sq.w]
    let c := T.isPushout.desc β.val α.val hComm
    let q := snd (flat.obj B) Y'.left ≫ Y'.hom
    have hβ : T.inl ≫ c = β.val := T.isPushout.inl_desc _ _ _
    have hα : T.inr ≫ c = α.val := T.isPushout.inr_desc _ _ _
    have hsq : CommSq c T.ι E.hom q := by
      constructor
      apply T.isPushout.hom_ext
      · rw [← Category.assoc, hβ, β.property, ← Category.assoc, T.inl_ι]
        change _ = (flat.obj B ◁ g.left) ≫ snd _ _ ≫ Y'.hom
        rw [whiskerLeft_snd_assoc, g.w]
      · rw [← Category.assoc, hα, α.property, ← Category.assoc, T.inr_ι]
        change _ = (flat.map i ▷ Y'.left) ≫ snd _ _ ≫ Y'.hom
        rw [whiskerRight_snd_assoc]
    have hT : T.ι = flat.map t.ι ≫ (flatTensorIso B Y.left).hom := hom_ext rfl
    have hLift : HasLiftingProperty T.ι E.hom := by
      let e : CategoryTheory.Arrow.mk (flat.map t.ι) ≅ CategoryTheory.Arrow.mk T.ι :=
        CategoryTheory.Arrow.isoMk (Iso.refl _) (flatTensorIso B Y.left)
          (by
            change 𝟙 T.pt ≫ T.ι = flat.map t.ι ≫ (flatTensorIso B Y.left).hom
            rw [Category.id_comp, hT])
      exact (HasLiftingProperty.iff_of_arrow_iso_left e E.hom).1
        ((hasLiftingProperty_flat_map_iff E.hom t.ι).2
          ((IsCartesianFibration.categoricalFibrations_of_arbitrary_base hp) _
            (categoricalAnodyneExtensions_pushoutObjObjι t (Or.inr hf))))
    obtain ⟨l⟩ := (hLift.sq_hasLift hsq).exists_lift
    let d := (flatMapOverEquiv B Y' E).symm ⟨l.l, l.fac_right⟩
    have hd : (flatMapOverEquiv B Y' E d).val = l.l :=
      congrArg Subtype.val ((flatMapOverEquiv B Y' E).apply_symm_apply ⟨l.l, l.fac_right⟩)
    refine CommSq.HasLift.mk' ⟨d, ?_, ?_⟩
    · apply (flatMapOverEquiv A Y' E).injective
      apply Subtype.ext
      rw [flatMapOverEquiv_comp_parameter, hd]
      have hInr : T.inr ≫ T.ι = flat.map i ▷ Y'.left := T.inr_ι
      calc
        _ = (T.inr ≫ T.ι) ≫ l.l := congrArg (· ≫ l.l) hInr.symm
        _ = α.val := by rw [Category.assoc, l.fac_left, hα]
    · apply (flatMapOverEquiv B X' E).injective
      apply Subtype.ext
      rw [flatMapOverEquiv_comp_precomp, hd]
      have hInl : T.inl ≫ T.ι = flat.obj B ◁ g.left := T.inl_ι
      calc
        _ = (T.inl ≫ T.ι) ≫ l.l := congrArg (· ≫ l.l) hInl.symm
        _ = β.val := by rw [Category.assoc, l.fac_left, hβ]
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalence_of_rlp_monomorphisms hr)

set_option backward.isDefEq.respectTransparency false in
private theorem cartesianEquivalence_flatToNatural [S.KanComplex] {Z : SSet.{u}}
    {p : Z ⟶ S} (hp : IsCartesianFibration p) :
    IsCartesianEquivalence ((flatOverAdjunction S).counit.app (MarkedSSetOver.mk (natural p hp) p)) := by
  let N := MarkedSSetOver.mk (natural p hp) p
  let i := (flatOverAdjunction S).counit.app N
  let : InnerFibration p := hp.innerFibration
  let : Z.Quasicategory := quasicategory_of_innerFibration p
  let K := equivalenceCore Z
  let : (K : SSet.{u}).KanComplex := kanComplex_equivalenceCore Z
  let j : sharp.obj (K : SSet.{u}) ⟶ N.left := ⟨K.ι, fun {e} _ ↦ by
    apply (mem_natural_marked_iff hp _).2
    apply (isCartesianEdge_iff_invStruct_of_kanBase p _).2
    apply edge_mem_equivalenceCore_iff.1
    rw [SSet.yonedaEquiv_comp]
    exact (yonedaEquiv e).2⟩
  have po : IsPushout (flat.map K.ι) (flatToSharp.app (K : SSet.{u})) i.left j := by
    apply isPushout_of_isPushout_hom
    · change IsPushout K.ι (𝟙 (K : SSet.{u})) (𝟙 Z) K.ι
      exact IsPushout.of_id_snd
    · intro e he
      have hm : yonedaEquiv e ∈ K.obj (Opposite.op ⦋1⦌) :=
        edge_mem_equivalenceCore_iff.2 ((isCartesianEdge_iff_invStruct_of_kanBase p e).1
          ((mem_natural_marked_iff hp e).1 he))
      exact Or.inr (Or.inl ⟨yonedaEquiv.symm ⟨yonedaEquiv e, hm⟩, trivial,
        yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)⟩)
  exact isCartesianEquivalence_of_markedAnodyne i
    (markedAnodyne.of_isPushout po (markedAnodyne_flatToSharp (K : SSet.{u})))

/-- The Joyal model structure on the slice at the original base. -/
@[instance_reducible] public def joyalSliceModel (S : SSet.{u}) : ModelCategory (Over S) :=
  @ModelCategory.over SSet.{u} _ S joyalModelCategory

local instance : ModelCategory SSet.{u} := joyalModelCategory
local instance : ModelCategory (Over S) := joyalSliceModel S

private theorem joyalSlice_cofibrations {X Y : Over S} (f : X ⟶ Y) :
    HomotopicalAlgebra.cofibrations (Over S) f ↔ Mono f.left := by
  change HomotopicalAlgebra.cofibrations SSet.{u} f.left ↔ _
  rw [joyalModelCategory_classes.1]

private theorem joyalSlice_weakEquivalences {X Y : Over S} (f : X ⟶ Y) :
    weakEquivalences (Over S) f ↔ categoricalEquivalences f.left := by
  change weakEquivalences SSet.{u} f.left ↔ _
  rw [joyalModelCategory_classes.2.1]

private theorem joyalSlice_fibrations {X Y : Over S} (f : X ⟶ Y) :
    fibrations (Over S) f ↔ categoricalFibrations f.left := by
  change fibrations SSet.{u} f.left ↔ _
  rw [joyalModelCategory_classes.2.2]

variable [ModelCategory (MarkedSSetOver S)]

/-- The first clause of HTT Proposition 3.1.5.3, over the original arbitrary base. -/
public theorem isQuillenAdjunction_flatOver
    (hC : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S) :
    @IsQuillenAdjunction (Over S) (MarkedSSetOver S) _ _ (joyalSliceModel S) _ _ _
      (flatOverAdjunction S) where
  map_cofibration _ _ f hf := by
    rw [hC]
    let : Mono f := Over.mono_of_mono_left f (hk := (joyalSlice_cofibrations f).1 hf)
    exact cofibrations_flatOver_map S f
  map_trivialCofibration _ _ f hf := by
    rw [trivialCofibrations, hC, hW]
    let : Mono f.left := (joyalSlice_cofibrations f).1 hf.1
    let : Mono f := Over.mono_of_mono_left f
    exact ⟨cofibrations_flatOver_map S f,
      cartesianEquivalence_flatOver_of_mono f ((joyalSlice_weakEquivalences f).1 hf.2)⟩

private theorem cartesianFibrant_of_isFibrant
    (hF : fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp)
    (Y : MarkedSSetOver S) (hY : IsFibrant Y) : IsCartesianFibrant Y := by
  have ht := (fibration_iff (terminal.from Y)).1 hY
  rw [hF] at ht
  intro A B i hi hw a
  have sq : CommSq a i (terminal.from Y) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((ht i ⟨hi, hw⟩).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

set_option backward.isDefEq.respectTransparency false in
omit [ModelCategory (MarkedSSetOver S)] in
/-- Over a Kan base, the original mate into a naturally marked Cartesian fibration
is a Cartesian equivalence exactly when its underlying slice map is a categorical equivalence. -/
public theorem flatOver_mate_iff_of_natural [S.KanComplex] {Z : SSet.{u}} {p : Z ⟶ S}
    (hp : IsCartesianFibration p) {X : Over S}
    (f : X ⟶ Over.mk p) :
    IsCartesianEquivalence ((flatOverAdjunction S).homEquiv X
      (MarkedSSetOver.mk (natural p hp) p) |>.symm f) ↔ categoricalEquivalences f.left := by
  let N := MarkedSSetOver.mk (natural p hp) p
  let W := cartesianEquivalences S
  let d := factorizationData (trivialCofibrations (Over S)) (fibrations (Over S)) f
  have hd : categoricalEquivalences d.i.left := (joyalSlice_weakEquivalences d.i).1 d.hi.2
  have heq : f.left = d.i.left ≫ d.p.left := congrArg Over.Hom.left d.fac.symm
  have hc : categoricalFibrations d.Z.hom := by
    rw [← d.p.w]
    exact categoricalFibrations.comp_mem _ _ ((joyalSlice_fibrations d.p).1 d.hp)
      (IsCartesianFibration.categoricalFibrations_of_arbitrary_base hp)
  have hZ : IsCartesianFibration d.Z.hom :=
    isCartesianFibration_iff_categoricalFibrations_of_kanComplex.2 hc
  let Z' := MarkedSSetOver.mk (natural d.Z.hom hZ) d.Z.hom
  have hEdge (e : (Δ[1] : SSet.{u}) ⟶ d.Z.left) (he : IsCartesianEdge d.Z.hom e) :
      IsCartesianEdge p (e ≫ d.p.left) := by
    let : InnerFibration d.Z.hom := hZ.innerFibration
    let : InnerFibration p := hp.innerFibration
    obtain ⟨v⟩ := (isCartesianEdge_iff_invStruct_of_kanBase d.Z.hom e).1 he
    apply (isCartesianEdge_iff_invStruct_of_kanBase p (e ≫ d.p.left)).2
    rw [SSet.yonedaEquiv_comp]
    exact ⟨(v.map d.p.left).ofEq (by rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge]; rfl)⟩
  let a : Z' ⟶ N :=
    (naturalOverHomEquiv hZ hp).symm ⟨Over.homMk d.p.left d.p.w, hEdge⟩
  let i := (flatOverAdjunction S).counit.app Z'
  have hMate : ((flatOverAdjunction S).homEquiv X N).symm f =
      ((flatOver S).map d.i ≫ i) ≫ a := by
    apply Over.OverMorphism.ext
    apply hom_ext
    change f.left = (d.i.left ≫ 𝟙 d.Z.left) ≫ d.p.left
    rw [Category.comp_id, heq]
  have hMono : Mono d.i.left := (joyalSlice_cofibrations d.i).1 d.hi.1
  have hi : W (((flatOver S).map d.i) ≫ i) :=
    W.comp_mem _ _ (cartesianEquivalence_flatOver_of_mono d.i hd) (cartesianEquivalence_flatToNatural hZ)
  have ha : W a ↔ categoricalEquivalences d.p.left := by
    have ht := (cartesianFibrationEquivalence_tfae hZ hp d.p.left d.p.w hEdge).out 3 1
    exact ht.trans (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _)
  rw [hMate, heq]
  exact ⟨fun h ↦ categoricalEquivalences.comp_mem _ _ hd (ha.1 (W.of_precomp _ _ hi h)),
    fun h ↦ W.comp_mem _ _ hi (ha.2 (categoricalEquivalences.of_precomp _ _ hd h))⟩

/-- Over a Kan base the literal mate for the original adjunction satisfies the
Quillen-equivalence criterion, using the original Cartesian slice classes. -/
public theorem flatOverQuillenCriterion [S.KanComplex]
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hF : fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp)
    (h : @IsQuillenAdjunction (Over S) (MarkedSSetOver S) _ _ (joyalSliceModel S) _ _ _
      (flatOverAdjunction S)) :
    letI := joyalSliceModel S
    h.WeakEquivalenceCriterion := by
  intro X Y _ hY f
  let a := ((flatOverAdjunction S).homEquiv X Y).symm f
  obtain ⟨Z, p, hp, ⟨e⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural Y).1
    (cartesianFibrant_of_isFibrant hF Y hY)
  let W := cartesianEquivalences S
  have hIso : W e.hom := isCartesianEquivalence_of_isIso e.hom
  let b := f ≫ (forgetOver S).map e.hom
  have hb : b.left = f.left ≫ e.hom.left.hom := rfl
  have he : categoricalEquivalences e.hom.left.hom :=
    categoricalEquivalences.of_isIso ((Over.forget _ ⋙ forget).map e.hom)
  have ht := flatOver_mate_iff_of_natural hp b
  rw [show ((flatOverAdjunction S).homEquiv X _).symm b = a ≫ e.hom from
    (flatOverAdjunction S).homEquiv_naturality_right_symm f e.hom, hb] at ht
  change WeakEquivalence f ↔ WeakEquivalence a
  simp only [weakEquivalence_iff, hW, joyalSlice_weakEquivalences]
  exact ⟨fun hf ↦ W.of_postcomp _ _ hIso (ht.2 (categoricalEquivalences.comp_mem _ _ hf he)),
    fun ha ↦ categoricalEquivalences.of_postcomp _ _ he (ht.1 (W.comp_mem _ _ ha hIso))⟩

/-- The printed Cartesian model structure admits the original left Quillen
adjunction, and over a Kan base its derived unit and counit are isomorphisms. -/
public theorem exists_flatMarkingQuillenComparison (S : SSet.{u}) :
    ∃ M : ModelCategory (MarkedSSetOver S), letI := M
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S ∧
      fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp ∧
      letI := joyalSliceModel S
      ∃ h : @IsQuillenAdjunction (Over S) (MarkedSSetOver S) _ _ (joyalSliceModel S) _ _ _
      (flatOverAdjunction S),
        ∀ (_ : S.KanComplex), IsIso h.derivedAdjunction.unit ∧ IsIso h.derivedAdjunction.counit := by
  obtain ⟨M, _, hC, hW, hF, _⟩ := exists_cartesianModelCategory S
  let := M
  let h := isQuillenAdjunction_flatOver hC hW
  refine ⟨M, hC, hW, hF, h, fun hKan ↦ ?_⟩
  let := hKan
  have : h.leftDerived.IsEquivalence := h.left_isEquivalence_iff_criterion.2
    (flatOverQuillenCriterion hW hF h)
  have : h.rightDerived.IsEquivalence := h.left_isEquivalence_iff_right.1 inferInstance
  exact ⟨inferInstance, inferInstance⟩

end

end HigherToposTheory.MarkedSSet
