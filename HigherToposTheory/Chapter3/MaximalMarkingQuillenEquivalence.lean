module

public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
public import HigherToposTheory.Chapter3.CartesianTrivialFibrations
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
public import LeanFormalizations.Quasicategories.SectionSpaceLimits

import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter3.SharpMappingRightFibration
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import HigherToposTheory.Chapter2.ContravariantSimplicialModel
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter1.GeometricKanLifting
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# The maximal-marking Quillen equivalence

[HTT Proposition 3.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=185)
(April 9, 2017, printed pp. 167–168). Forgetting the marking and maximally marking
give a Quillen equivalence between the localized marked model and the contravariant
model, over any simplicial set.
-/

public section

open CategoryTheory Opposite Limits MorphismProperty HomotopicalAlgebra SSet MonoidalCategory
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

variable {S : SSet.{u}}

/-- The weak equivalences of HTT's model `C₂` are the maps that are Cartesian
equivalences after maximally marking source and target. -/
def maximalMarkingEquivalences (S : SSet.{u}) : MorphismProperty (MarkedSSetOver S) :=
  (cartesianEquivalences S).inverseImage (forgetOver S ⋙ sharpOver S)

private abbrev restrict {A B : Over S} (f : A ⟶ B) {Z : SSet.{u}} (p : Z ⟶ S) :
    sectionSpace p B.hom ⟶ sectionSpace p A.hom :=
  (sectionSpaceFunctor p).map f.op

set_option backward.isDefEq.respectTransparency false in
private theorem sharp_restrict_iff {A B : Over S} (f : A ⟶ B)
    {Z : SSet.{u}} (p : Z ⟶ S) (hp : IsCartesianFibration p) :
    HasSimplicialHomotopyInverse
      (sharpMapOverPrecomp ((sharpOver S).map f) (MarkedSSetOver.mk (natural p hp) p)) ↔
    HasSimplicialHomotopyInverse (restrict f ((cartesianEdgeSubcomplex p).ι ≫ p)) := by
  obtain ⟨A, a, rfl⟩ := Over.mk_surjective A
  obtain ⟨B, b, rfl⟩ := Over.mk_surjective B
  obtain ⟨i, w, rfl⟩ := Over.homMk_surjective f
  change A ⟶ B at i
  change i ≫ b = a at w
  subst a
  let q := (cartesianEdgeSubcomplex p).ι ≫ p
  let E := MarkedSSetOver.mk (natural p hp) p
  let MA := MarkedSSetOver.mk (sharp.obj A) (i ≫ b)
  let MB := MarkedSSetOver.mk (sharp.obj B) b
  let eA := sharpMapOverSharpIsoRightSections (i ≫ b) hp
  let eB := sharpMapOverSharpIsoRightSections b hp
  let m : MA ⟶ MB := Over.homMk (sharp.map i) (hom_ext rfl)
  let : (sectionSpace q b).KanComplex :=
    kanComplex_sectionSpace_of_isRightFibration hp.isRightFibration_cartesianEdgeSubcomplex b
  let : (sectionSpace q (i ≫ b)).KanComplex :=
    kanComplex_sectionSpace_of_isRightFibration hp.isRightFibration_cartesianEdgeSubcomplex _
  let : (sharpMapOver MB E : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ (rlp_markedAnodyne_naturalHom hp)).1
  let : (sharpMapOver MA E : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ (rlp_markedAnodyne_naturalHom hp)).1
  have h : sectionSpaceRestriction i q b ≫ eA.inv = eB.inv ≫ sharpMapOverPrecomp m E := by
    apply (cancel_mono (sharpMapOver MA E).ι).1
    rw [Category.assoc, Category.assoc, sharpMapOverPrecomp_ι]
    exact sectionSpaceRestriction_comp_sharpMapOverSharpIsoRightSections_inv b hp i
  change HasSimplicialHomotopyInverse (sharpMapOverPrecomp m E) ↔
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i q b ≫ eqToHom rfl)
  rw [eqToHom_refl, Category.comp_id]
  constructor
  · apply hasSimplicialHomotopyInverse_of_iso_square _ _ eB.hom eA.hom
    rw [← cancel_mono eA.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc, h, Iso.hom_inv_id_assoc]
  · exact hasSimplicialHomotopyInverse_of_iso_square _ _ eB.inv eA.inv h

private def sectionSpaceIsoOfIso {Z Z' : SSet.{u}}
    (p : Z ⟶ S) (q : Z' ⟶ S) (e : Z ≅ Z') (w : e.hom ≫ q = p) (A : Over S) :
    sectionSpace p A.hom ≅ sectionSpace q A.hom where
  hom := sectionSpacePostcompose p q e.hom w A.hom
  inv := sectionSpacePostcompose q p e.inv (by rw [← w, Iso.inv_hom_id_assoc]) A.hom
  hom_inv_id := by
    apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_comp_postcompose, ← Category.id_comp
      (sectionSpacePostcompose p q e.hom w A.hom), sectionSpaceHomEquiv_comp_postcompose,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_comp_postcompose, ← Category.id_comp
      (sectionSpacePostcompose q p e.inv (by rw [← w, Iso.inv_hom_id_assoc]) A.hom),
      sectionSpaceHomEquiv_comp_postcompose, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem restrict_iso_iff {A B : Over S} (f : A ⟶ B)
    {Z Z' : SSet.{u}} (p : Z ⟶ S) (q : Z' ⟶ S) (e : Z ≅ Z') (w : e.hom ≫ q = p)
    (hp : IsRightFibration p) (hq : IsRightFibration q) :
    HasSimplicialHomotopyInverse (restrict f p) ↔ HasSimplicialHomotopyInverse (restrict f q) := by
  let a := sectionSpaceIsoOfIso p q e w A
  let b := sectionSpaceIsoOfIso p q e w B
  let : (sectionSpace p A.hom).KanComplex := kanComplex_sectionSpace_of_isRightFibration hp _
  let : (sectionSpace p B.hom).KanComplex := kanComplex_sectionSpace_of_isRightFibration hp _
  let : (sectionSpace q A.hom).KanComplex := kanComplex_sectionSpace_of_isRightFibration hq _
  let : (sectionSpace q B.hom).KanComplex := kanComplex_sectionSpace_of_isRightFibration hq _
  have h : restrict f p ≫ a.hom = b.hom ≫ restrict f q :=
    (sectionSpacePostcomposeNatTrans p q e.hom w).naturality f.op
  refine ⟨hasSimplicialHomotopyInverse_of_iso_square _ _ b.hom a.hom h, ?_⟩
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ b.inv a.inv
  rw [← cancel_mono a.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h,
    Iso.inv_hom_id_assoc]

private def cartesianEdgeInclusionIso {Z : SSet.{u}} (p : Z ⟶ S)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ Z, IsCartesianEdge p e) :
    (cartesianEdgeSubcomplex p : SSet.{u}) ≅ Z :=
  SSet.Subcomplex.eqToIso (eq_top_iff.mpr fun _ _ _ ↦ fun _ ↦ h _) ≪≫ SSet.Subcomplex.topIso Z

private theorem cartesianEdgeInclusionIso_hom {Z : SSet.{u}} (p : Z ⟶ S)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ Z, IsCartesianEdge p e) :
    (cartesianEdgeInclusionIso p h).hom = (cartesianEdgeSubcomplex p).ι := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The actual sharp mapping tests on the maximal marking agree with restriction
of sections into every right fibration over the original base. -/
theorem maximalMarkingEquivalences_iff_rightFibrationSections {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) :
    maximalMarkingEquivalences S f ↔
      ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S), IsRightFibration p →
        HasSimplicialHomotopyInverse ((sectionSpaceFunctor p).map ((forgetOver S).map f).op) := by
  let g := (forgetOver S).map f
  change IsCartesianEquivalence ((sharpOver S).map g) ↔ _
  rw [isCartesianEquivalence_iff_sharpMapOverPrecomp]
  constructor
  · intro test Z p hp
    obtain ⟨hCart, hAll⟩ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp
    let e := cartesianEdgeInclusionIso p hAll
    exact (restrict_iso_iff g ((cartesianEdgeSubcomplex p).ι ≫ p) p e
      (by rw [cartesianEdgeInclusionIso_hom]) hCart.isRightFibration_cartesianEdgeSubcomplex hp).1 ((sharp_restrict_iff g p hCart).1 (test p hCart))
  · intro test Z p hp
    exact (sharp_restrict_iff g p hp).2 (test _ hp.isRightFibration_cartesianEdgeSubcomplex)

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private abbrev sectionTest (S : SSet.{u}) : MorphismProperty (Over S) :=
  fun _ _ f ↦ ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S), IsRightFibration p →
    simplicialGeometricWeakEquivalences (restrict f p)

private theorem restrict_comp {A B C : Over S} (i : A ⟶ B) (p : B ⟶ C)
    {Z : SSet.{u}} (q : Z ⟶ S) :
    restrict (i ≫ p) q = restrict p q ≫ restrict i q := by
  exact (sectionSpaceFunctor q).map_comp p.op i.op

private theorem sectionTest_comp {A B C : Over S} (i : A ⟶ B) (p : B ⟶ C)
    (hi : sectionTest S i) (hp : sectionTest S p) : sectionTest S (i ≫ p) := by
  intro Z q hq
  rw [restrict_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hp q hq) (hi q hq)

private theorem sectionTest_of_precomp {A B C : Over S} (i : A ⟶ B) (p : B ⟶ C)
    (hi : sectionTest S i) (h : sectionTest S (i ≫ p)) : sectionTest S p := by
  intro Z q hq
  have hh := h q hq
  rw [restrict_comp] at hh
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _ (hi q hq) hh

private theorem sectionTest_of_postcomp {A B C : Over S} (i : A ⟶ B) (p : B ⟶ C)
    (hp : sectionTest S p) (h : sectionTest S (i ≫ p)) : sectionTest S i := by
  intro Z q hq
  have hh := h q hq
  rw [restrict_comp] at hh
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ (hp q hq) hh

private theorem restrict_rlp_monomorphisms_of_trivialCofibration {A B : Over S} (f : A ⟶ B)
    (hf : contravariantCofibrations S f) (hw : contravariantHEquivalences S f)
    {Z : SSet.{u}} (p : Z ⟶ S) (hp : IsRightFibration p) :
    (monomorphisms SSet.{u}).rlp (restrict f p) := by
  intro K L j hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let ZA := Over.mk p
  let a' : (sliceSimplicialTensor S K).obj B ⟶ ZA :=
    (sliceSimplicialTensorHomEquiv B ZA K).symm (sectionSpaceHomEquiv p B.hom K a)
  let b' : (sliceSimplicialTensor S L).obj A ⟶ ZA :=
    (sliceSimplicialTensorHomEquiv A ZA L).symm (sectionSpaceHomEquiv p A.hom L b)
  let P := isPushout_sliceSimplicialPushoutProduct f j
  have compat : sliceSimplicialTensorMap f (𝟙 K) ≫ a' =
      sliceSimplicialTensorMap (𝟙 A) j ≫ b' := by
    apply Over.OverMorphism.ext
    have eq := congrArg (fun h ↦ (sectionSpaceHomEquiv p A.hom K h).val) sq.w
    rw [sectionSpaceHomEquiv_comp_map, sectionSpaceHomEquiv_comp_parameter] at eq
    change (f.left ⊗ₘ 𝟙 K) ≫ (sectionSpaceHomEquiv p B.hom K a).val =
      (𝟙 A.left ⊗ₘ j) ≫ (sectionSpaceHomEquiv p A.hom L b).val
    simpa only [tensorHom_id, id_tensorHom] using eq
  let c := P.desc a' b' compat
  obtain ⟨hC, hW⟩ := contravariantCofibrations_sliceSimplicialPushoutProduct f j hf hj
  let : Mono (sliceSimplicialPushoutProduct f j).left := (contravariantCofibrations_iff _).1 hC
  obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence
    (sliceSimplicialPushoutProduct f j) (hW (Or.inl hw))
    ((isRightFibration_iff_rightFibrations p).1 hp) c
  have hl₁ : sliceSimplicialTensorMap (𝟙 B) j ≫ l = a' := by
    have eq := congrArg (sliceSimplicialPushoutProductInl f j ≫ ·) hl
    rw [← Category.assoc, P.inl_desc] at eq
    have w : sliceSimplicialPushoutProductInl f j ≫ sliceSimplicialPushoutProduct f j =
        sliceSimplicialTensorMap (𝟙 B) j := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, Over.id_left, id_tensorHom]
      exact (sliceTensorPushoutSquare f j).inl_ι
    exact w ▸ eq
  have hl₂ : sliceSimplicialTensorMap f (𝟙 L) ≫ l = b' := by
    have eq := congrArg (sliceSimplicialPushoutProductInr f j ≫ ·) hl
    rw [← Category.assoc, P.inr_desc] at eq
    have w : sliceSimplicialPushoutProductInr f j ≫ sliceSimplicialPushoutProduct f j =
        sliceSimplicialTensorMap f (𝟙 L) := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, tensorHom_id]
      exact (sliceTensorPushoutSquare f j).inr_ι
    exact w ▸ eq
  let k := (sectionSpaceHomEquiv p B.hom L).symm (sliceSimplicialTensorHomEquiv B ZA L l)
  have hk : (sectionSpaceHomEquiv p B.hom L k).val = l.left :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine ⟨⟨{ l := k, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_comp_parameter, hk]
    have eq := congrArg Over.Hom.left hl₁
    change (𝟙 B.left ⊗ₘ j) ≫ l.left = (sectionSpaceHomEquiv p B.hom K a).val at eq
    simpa only [id_tensorHom] using eq
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_comp_map, hk]
    have eq := congrArg Over.Hom.left hl₂
    change (f.left ⊗ₘ 𝟙 L) ≫ l.left = (sectionSpaceHomEquiv p A.hom L b).val at eq
    simpa only [tensorHom_id] using eq

private theorem sectionTest_of_weakEquivalence [ModelCategory (Over S)]
    (hC : HomotopicalAlgebra.cofibrations (Over S) = contravariantCofibrations S)
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    {A B : Over S} (f : A ⟶ B) (hf : weakEquivalences (Over S) f) : sectionTest S f := by
  have cof (X : Over S) : IsCofibrant X := by
    rw [isCofibrant_iff, cofibration_iff, hC, contravariantCofibrations_iff]
    have h := (initialIsInitial (C := Over S)).isInitialObj (Over.forget S)
    let e := h.uniqueUpToIso initialIsInitial
    have w : (initial.to X).left = e.hom ≫ initial.to X.left := h.hom_ext _ _
    rw [w]
    infer_instance
  let := cof A
  let := cof B
  let := (weakEquivalence_iff f).2 hf
  let d : CofibrantBrownFactorization f := Classical.arbitrary _
  have hTest {X Y : Over S} (g : X ⟶ Y) (hg : Cofibration g) (hw : WeakEquivalence g) :
      sectionTest S g := by
    intro Z q hq
    have co : contravariantCofibrations S g := hC ▸ (cofibration_iff g).1 hg
    have we : contravariantHEquivalences S g := hW ▸ (weakEquivalence_iff g).1 hw
    have hr := restrict_rlp_monomorphisms_of_trivialCofibration g co we q hq
    let : (sectionSpace q X.hom).KanComplex := kanComplex_sectionSpace_of_isRightFibration hq _
    let : (sectionSpace q Y.hom).KanComplex := kanComplex_sectionSpace_of_isRightFibration hq _
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hr))
  have hi := hTest d.i ((cofibration_iff d.i).2 d.hi) inferInstance
  have hs := hTest d.s inferInstance inferInstance
  have hId : sectionTest S (d.s ≫ d.p) := by
    intro Z q hq
    change simplicialGeometricWeakEquivalences ((sectionSpaceFunctor q).map (d.s ≫ d.p).op)
    rw [d.s_p]
    change simplicialGeometricWeakEquivalences ((sectionSpaceFunctor q).map (𝟙 (op B)))
    rw [(sectionSpaceFunctor q).map_id]
    exact simplicialGeometricWeakEquivalences.id_mem _
  exact d.fac ▸ sectionTest_comp d.i d.p hi (sectionTest_of_precomp d.s d.p hs hId)

private def sectionPoint {A Z : Over S} (f : A ⟶ Z) :
    (Δ[0] : SSet.{u}) ⟶ sectionSpace Z.hom A.hom :=
  (sectionSpaceHomEquiv Z.hom A.hom _).symm
    ⟨fst _ _ ≫ f.left, by rw [Category.assoc, Over.w]⟩

private theorem sectionPoint_family {A Z : Over S} (f : A ⟶ Z) :
    (sectionSpaceHomEquiv Z.hom A.hom _ (sectionPoint f)).val = fst _ _ ≫ f.left :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem sectionPoint_restrict {A B Z : Over S} (f : A ⟶ B) (g : B ⟶ Z) :
    sectionPoint g ≫ restrict f Z.hom = sectionPoint (f ≫ g) := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceHomEquiv_comp_map, sectionPoint_family, sectionPoint_family, Over.comp_left,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]

private def pointInsertion (X : SSet.{u}) : X ⟶ X ⊗ (Δ[0] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)

private theorem pointInsertion_fst (X : SSet.{u}) :
    pointInsertion X ≫ fst X Δ[0] = 𝟙 X :=
  CartesianMonoidalCategory.lift_fst _ _

private def mapOfSectionPoint {A Z : Over S}
    (v : (Δ[0] : SSet.{u}) ⟶ sectionSpace Z.hom A.hom) : A ⟶ Z :=
  let s := sectionSpaceHomEquiv Z.hom A.hom _ v
  Over.homMk (pointInsertion A.left ≫ s.val) (by
    rw [Category.assoc, s.property, ← Category.assoc, pointInsertion_fst, Category.id_comp])

private theorem sectionPoint_mapOfSectionPoint {A Z : Over S}
    (v : (Δ[0] : SSet.{u}) ⟶ sectionSpace Z.hom A.hom) :
    sectionPoint (mapOfSectionPoint v) = v := by
  apply sectionSpace_hom_ext
  rw [sectionPoint_family]
  change fst A.left Δ[0] ≫ pointInsertion A.left ≫ _ = _
  have h : fst A.left Δ[0] ≫ pointInsertion A.left = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, pointInsertion_fst, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, h, Category.id_comp]

private theorem sectionPoint_injective {A Z : Over S} :
    Function.Injective (sectionPoint (A := A) (Z := Z)) := by
  intro a b h
  apply Over.OverMorphism.ext
  have he := congrArg (fun v ↦ (sectionSpaceHomEquiv Z.hom A.hom _ v).val) h
  rw [sectionPoint_family, sectionPoint_family] at he
  have eq := congrArg (pointInsertion A.left ≫ ·) he
  simpa only [← Category.assoc, pointInsertion_fst, Category.id_comp] using eq

private theorem homotopicOver_of_equal_restriction {A B Z : Over S}
    (i : A ⟶ B) {f g : B ⟶ Z} (h : i ≫ f = i ≫ g)
    (hr : (monomorphisms SSet.{u}).rlp (restrict i Z.hom)) :
    SimplicialHomotopicOver f g := by
  have he : sectionPoint f ≫ restrict i Z.hom = sectionPoint g ≫ restrict i Z.hom := by
    rw [sectionPoint_restrict, sectionPoint_restrict, h]
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hr he rfl
  let I := coherentIso.{u}
  let t : I ⟶ (Δ[0] : SSet.{u}) ⊗ I :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let k := t ≫ H
  let s := sectionSpaceHomEquiv Z.hom B.hom I k
  have hEnd (v : (Δ[0] : SSet.{u}) ⟶ I) (m : B ⟶ Z)
      (hm : CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u})) v ≫ H = sectionPoint m) :
      CartesianMonoidalCategory.lift (𝟙 B.left) (stdSimplex.isTerminalObj₀.from _ ≫ v) ≫ s.val =
        m.left := by
    have hv : v ≫ t = CartesianMonoidalCategory.lift (𝟙 _) v := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [t, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    have hk : v ≫ k = sectionPoint m := by rw [← Category.assoc, hv, hm]
    have hs := sectionSpaceHomEquiv_comp_parameter Z.hom B.hom k v
    rw [hk, sectionPoint_family] at hs
    have eq := congrArg (pointInsertion B.left ≫ ·) hs.symm
    rw [← Category.assoc, ← Category.assoc, pointInsertion_fst, Category.id_comp] at eq
    convert eq using 2
    apply CartesianMonoidalCategory.hom_ext
    · simp only [pointInsertion, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_fst]
    · simp only [pointInsertion, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
  have hc (x : I _⦋0⦌) : stdSimplex.isTerminalObj₀.from B.left ≫ SSet.const x = SSet.const x := by
    rw [SSet.comp_const]
  have hLeft := hEnd (SSet.const coherentIso.x₀) f h₀
  have hRight := hEnd (SSet.const coherentIso.x₁) g h₁
  rw [hc] at hLeft hRight
  let H' := homotopyOfCoherentCylinder s.val hLeft hRight
  refine ⟨H', ?_⟩
  let edge : (Δ[1] : SSet.{u}) ⟶ I := SSet.yonedaEquiv.symm coherentIso.hom.edge
  change ((B.left ◁ edge) ≫ s.val) ≫ Z.hom = _
  rw [Category.assoc, s.property, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem sectionTest_weakEquivalence_of_mono_rightFibrations {A B : Over S} (i : A ⟶ B)
    [Mono i.left] (hA : IsRightFibration A.hom) (hB : IsRightFibration B.hom)
    (hi : sectionTest S i) : contravariantHEquivalences S i := by
  have lifts {Z : SSet.{u}} (p : Z ⟶ S) (hp : IsRightFibration p) :
      (monomorphisms SSet.{u}).rlp (restrict i p) := by
    let : Fibration (restrict i p) := by
      change Fibration (sectionSpaceRestriction i.left p B.hom ≫ _)
      rw [← sectionSpaceRestrictTo_eq p i.left i.w]
      exact fibration_sectionSpaceRestrictTo ((isRightFibration_iff_rightFibrations p).1 hp)
        i.left i.w
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 (hi p hp)
  have h := lifts A.hom hA (initial.to (Δ[0] : SSet.{u})) inferInstance
  let sq : CommSq (initial.to (sectionSpace A.hom B.hom)) (initial.to (Δ[0] : SSet.{u}))
      (restrict i A.hom) (sectionPoint (𝟙 A)) := ⟨initialIsInitial.hom_ext _ _⟩
  let r := mapOfSectionPoint (Z := A) (A := B) sq.lift
  have hr : i ≫ r = 𝟙 A := by
    apply sectionPoint_injective
    rw [← sectionPoint_restrict, show sectionPoint r = sq.lift from sectionPoint_mapOfSectionPoint _]
    exact sq.fac_right
  have hInv : HasSimplicialHomotopyInverseOver i := by
    refine ⟨r, ?_, homotopicOver_of_equal_restriction i ?_ (lifts B.hom hB)⟩
    · rw [hr]
      exact ⟨simplicialHomotopyOfCylinder (fst A.left Δ[1]) (SSet.ι₀_fst _) (SSet.ι₁_fst _),
        rfl⟩
    · rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  have ha := (isRightFibration_iff_rightFibrations A.hom).1 hA
  have hb := (isRightFibration_iff_rightFibrations B.hom).1 hB
  exact contravariantHEquivalences_of_rightFibrationPointwiseEquivalence i ha hb
    (((rightFibrationPointwiseEquivalence_tfae i ha hb).out 2 1).1 hInv)

private theorem weakEquivalence_of_sectionTest [ModelCategory (Over S)]
    (hC : HomotopicalAlgebra.cofibrations (Over S) = contravariantCofibrations S)
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hF : fibrations (Over S) = contravariantHFibrations S)
    {A B : Over S} (f : A ⟶ B) (hf : sectionTest S f) : weakEquivalences (Over S) f := by
  let K := factorizationData (trivialCofibrations (Over S)) (fibrations (Over S))
    (Over.mkIdTerminal.from B)
  let M := factorizationData (trivialCofibrations (Over S)) (fibrations (Over S)) (f ≫ K.i)
  let N := factorizationData (HomotopicalAlgebra.cofibrations (Over S))
    (trivialFibrations (Over S)) M.p
  have hRight {Z : Over S} (t : Z ⟶ Over.mk (𝟙 S)) (ht : fibrations (Over S) t) :
      IsRightFibration Z.hom := isRightFibration_hom_of_contravariantHFibrations t (hF ▸ ht)
  have hSource := hRight (M.p ≫ K.p) ((fibrations _).comp_mem _ _ M.hp K.hp)
  have hTarget := hRight (N.p ≫ K.p) ((fibrations _).comp_mem _ _ N.hp.1 K.hp)
  have hTest {X Y : Over S} (g : X ⟶ Y) (hg : weakEquivalences (Over S) g) :=
    sectionTest_of_weakEquivalence hC hW g hg
  have hM : sectionTest S M.p := sectionTest_of_precomp M.i M.p (hTest M.i M.hi.2)
    (M.fac.symm ▸ sectionTest_comp f K.i hf (hTest K.i K.hi.2))
  have hN : sectionTest S N.i := sectionTest_of_postcomp N.i N.p (hTest N.p N.hp.2)
    (N.fac.symm ▸ hM)
  let : Mono N.i.left := (contravariantCofibrations_iff _).1 (hC ▸ N.hi)
  have hNi : weakEquivalences (Over S) N.i :=
    hW.symm ▸ sectionTest_weakEquivalence_of_mono_rightFibrations N.i hSource hTarget hN
  have hMp : weakEquivalences (Over S) M.p :=
    N.fac ▸ (weakEquivalences (Over S)).comp_mem _ _ hNi N.hp.2
  exact (weakEquivalences (Over S)).of_postcomp f K.i K.hi.2
    (M.fac ▸ (weakEquivalences (Over S)).comp_mem _ _ M.hi.2 hMp)

/-- The weak class of the contravariant model is detected on the actual restriction
of section spaces into right fibrations over the original base. -/
theorem contravariantHEquivalences_iff_rightFibrationSections {A B : Over S} (f : A ⟶ B) :
    contravariantHEquivalences S f ↔
      ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S), IsRightFibration p →
        HasSimplicialHomotopyInverse ((sectionSpaceFunctor p).map f.op) := by
  obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory S
  let := M
  have h' : contravariantHEquivalences S f ↔ sectionTest S f :=
    ⟨fun hf ↦ sectionTest_of_weakEquivalence hC hW f (hW.symm ▸ hf),
      fun hf ↦ hW ▸ weakEquivalence_of_sectionTest hC hW hF f hf⟩
  apply h'.trans
  refine forall_congr' fun Z ↦ forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  let : (sectionSpace p A.hom).KanComplex := kanComplex_sectionSpace_of_isRightFibration hp _
  let : (sectionSpace p B.hom).KanComplex := kanComplex_sectionSpace_of_isRightFibration hp _
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _)

/-- Forgetting marks preserves and detects the weak equivalences from `C₂` to `C₃`. -/
theorem maximalMarkingEquivalences_iff_contravariant {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    maximalMarkingEquivalences S f ↔ contravariantHEquivalences S ((forgetOver S).map f) :=
  (maximalMarkingEquivalences_iff_rightFibrationSections f).trans
    (contravariantHEquivalences_iff_rightFibrationSections ((forgetOver S).map f)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A factorization in the unmarked slice lifts by giving the middle object the
marking pulled back from the target along the right factor. -/
private theorem factorMarked {C F : MorphismProperty (Over S)}
    {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (d : MapFactorizationData C F ((forgetOver S).map f)) :
    ∃ (Z : MarkedSSetOver S) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      (C.inverseImage (forgetOver S)) i ∧ (F.inverseImage (forgetOver S)) p ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ Z.left.obj, e ≫ p.left.hom ∈ Y.left.marked → e ∈ Z.left.marked := by
  let Z := MarkedSSetOver.mk (Y.left.comap d.p.left) d.Z.hom
  let p : Z ⟶ Y := Over.homMk (Y.left.comapHom d.p.left) (hom_ext d.p.w)
  have fac : d.i.left ≫ d.p.left = f.left.hom := congrArg Over.Hom.left d.fac
  let i : X ⟶ Z := Over.homMk
    { hom := d.i.left
      map_mem := fun {e} he ↦ by
        change (e ≫ d.i.left) ≫ d.p.left ∈ Y.left.marked
        rw [Category.assoc, fac]
        exact f.left.map_mem he }
    (hom_ext d.i.w)
  exact ⟨Z, i, p, Over.OverMorphism.ext (hom_ext fac), d.hi, d.hp, fun _ he ↦ he⟩

private theorem hasLiftingProperty_of_forgetOver {A B X Y : MarkedSSetOver S}
    (i : A ⟶ B) (p : X ⟶ Y)
    (hp : ∀ e : (Δ[1] : SSet.{u}) ⟶ X.left.obj,
      e ≫ p.left.hom ∈ Y.left.marked → e ∈ X.left.marked)
    (h : HasLiftingProperty ((forgetOver S).map i) ((forgetOver S).map p)) :
    HasLiftingProperty i p := by
  let := h
  refine ⟨fun {a b} sq ↦ ?_⟩
  let t := sq.map (forgetOver S)
  let l : B ⟶ X := Over.homMk
    { hom := t.lift.left
      map_mem := fun {e} he ↦ hp (e ≫ t.lift.left) (by
        have eq : t.lift.left ≫ p.left.hom = b.left.hom := congrArg Over.Hom.left t.fac_right
        have eq' : (e ≫ t.lift.left) ≫ p.left.hom = e ≫ b.left.hom :=
          (Category.assoc _ _ _).trans (congrArg (e ≫ ·) eq)
        exact eq'.symm ▸ b.left.map_mem he) }
    (hom_ext t.lift.w)
  exact ⟨⟨⟨l, Over.OverMorphism.ext (hom_ext (congrArg Over.Hom.left t.fac_left)),
    Over.OverMorphism.ext (hom_ext (congrArg Over.Hom.left t.fac_right))⟩⟩⟩

private theorem hasFactorization_inverseImage_rlp {C F : MorphismProperty (Over S)}
    [IsWeakFactorizationSystem C F] :
    HasFactorization (C.inverseImage (forgetOver S)) (C.inverseImage (forgetOver S)).rlp where
  nonempty_mapFactorizationData f := by
    obtain ⟨Z, i, p, fac, hi, hp, hMark⟩ := factorMarked f
      (factorizationData C F ((forgetOver S).map f))
    exact ⟨⟨Z, i, p, fac, hi, fun _ _ j hj ↦
      hasLiftingProperty_of_forgetOver j p hMark (hasLiftingProperty_of_wfs _ _ hj hp)⟩⟩

private theorem weakFactorization_inverseImage_rlp {C F : MorphismProperty (Over S)}
    [C.IsStableUnderRetracts] [IsWeakFactorizationSystem C F] :
    IsWeakFactorizationSystem (C.inverseImage (forgetOver S)) (C.inverseImage (forgetOver S)).rlp := by
  let := hasFactorization_inverseImage_rlp (S := S) (C := C) (F := F)
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp ↦ hp i hi)

@[instance_reducible] private def maximalMarkingModel [ModelCategory (Over S)]
    (hC : HomotopicalAlgebra.cofibrations (Over S) = contravariantCofibrations S) :
    ModelCategory (MarkedSSetOver S) := by
  let U := forgetOver S
  let C := (HomotopicalAlgebra.cofibrations (Over S)).inverseImage U
  let W := (weakEquivalences (Over S)).inverseImage U
  letI : CategoryWithCofibrations (MarkedSSetOver S) := ⟨C⟩
  letI : CategoryWithWeakEquivalences (MarkedSSetOver S) := ⟨W⟩
  letI : CategoryWithFibrations (MarkedSSetOver S) := ⟨(C ⊓ W).rlp⟩
  letI : (weakEquivalences (MarkedSSetOver S)).HasTwoOutOfThreeProperty :=
    inferInstanceAs W.HasTwoOutOfThreeProperty
  have hTF : trivialFibrations (MarkedSSetOver S) = C.rlp := by
    apply le_antisymm
    · intro X Y f hf
      let d := factorizationData (HomotopicalAlgebra.cofibrations (Over S))
        (trivialFibrations (Over S)) (U.map f)
      obtain ⟨Z, i, p, fac, hi, hp, hMark⟩ := factorMarked f d
      have hiW : W i := by
        have hComp : weakEquivalences (Over S) (U.map i ≫ U.map p) := by
          rw [← U.map_comp, fac]
          exact hf.2
        exact (weakEquivalences (Over S)).of_postcomp _ _ hp.2 hComp
      have hLift : HasLiftingProperty i f := hf.1 i ⟨hi, hiW⟩
      let := hLift
      let sq : CommSq (𝟙 X) i f p := ⟨(Category.id_comp _).trans fac.symm⟩
      have hRetract : RetractArrow f p :=
        { i := Arrow.homMk' i (𝟙 Y) (fac.trans (Category.comp_id f).symm)
          r := Arrow.homMk' sq.lift (𝟙 Y) (sq.fac_right.trans (Category.comp_id p).symm)
          retract := Arrow.hom_ext _ _ sq.fac_left (Category.id_comp _) }
      exact C.rlp.of_retract hRetract fun _ _ j hj ↦
        hasLiftingProperty_of_forgetOver j p hMark (hasLiftingProperty_of_wfs (W₁ := HomotopicalAlgebra.cofibrations (Over S))
          (W₂ := trivialFibrations (Over S)) _ _ hj hp)
    · intro X Y f hf
      refine ⟨fun A B i hi ↦ hf i hi.1, ?_⟩
      -- Minimal markings turn every underlying cofibration into a marked test.
      have hu : (trivialFibrations (Over S)) (U.map f) := by
        rw [← cofibrations_rlp]
        intro A B i hi
        apply (Adjunction.hasLiftingProperty_iff (flatOverAdjunction S) i f).1
        apply hf
        change HomotopicalAlgebra.cofibrations (Over S) (U.map ((flatOver S).map i))
        rw [hC] at hi ⊢
        exact hi
      exact hu.2
  letI : IsWeakFactorizationSystem (trivialCofibrations (MarkedSSetOver S))
      (fibrations (MarkedSSetOver S)) :=
    weakFactorization_inverseImage_rlp (C := trivialCofibrations (Over S))
      (F := fibrations (Over S))
  letI : IsWeakFactorizationSystem (HomotopicalAlgebra.cofibrations (MarkedSSetOver S))
      (trivialFibrations (MarkedSSetOver S)) := by
    rw [hTF]
    exact weakFactorization_inverseImage_rlp (C := HomotopicalAlgebra.cofibrations (Over S))
      (F := trivialFibrations (Over S))
  exact ModelCategory.mk' _

/-- The original maximal-marking unit is inverted by the localized marked model,
since its underlying map in the slice is the identity. -/
theorem maximalMarkingEquivalences_sharpOverAdjunction_unit (X : MarkedSSetOver S) :
    maximalMarkingEquivalences S ((sharpOverAdjunction S).unit.app X) := by
  rw [maximalMarkingEquivalences_iff_contravariant]
  have eq : (forgetOver S).map ((sharpOverAdjunction S).unit.app X) =
      𝟙 ((forgetOver S).obj X) :=
    Over.OverMorphism.ext (sharpOverAdjunction_unit_hom S X)
  rw [eq]
  obtain ⟨M, _, hW, _⟩ := exists_contravariantModelCategory S
  let := M
  rw [← hW]
  exact (weakEquivalences _).id_mem _

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 3.1.5.6. The original forgetful and maximal-marking adjunction
is a Quillen equivalence for the actual models `C₂` and `C₃` over every simplicial
set. The weak class of `C₂` is tested after maximal marking, and its cofibrations
are exactly the underlying monomorphisms. -/
theorem exists_maximalMarkingQuillenEquivalence (S : SSet.{u}) :
    ∃ (M₂ : ModelCategory (MarkedSSetOver S)) (M₃ : ModelCategory (Over S)), letI := M₂; letI := M₃
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      weakEquivalences (MarkedSSetOver S) = maximalMarkingEquivalences S ∧
      HomotopicalAlgebra.cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      ∃ h : IsQuillenAdjunction (sharpOverAdjunction S),
        h.leftDerived.IsEquivalence ∧ h.rightDerived.IsEquivalence := by
  obtain ⟨M₃, hC₃, hW₃, hF₃⟩ := exists_contravariantModelCategory S
  let := M₃
  let M₂ := maximalMarkingModel hC₃
  let := M₂
  let U := forgetOver S
  have hC₂ : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S := by
    change (HomotopicalAlgebra.cofibrations (Over S)).inverseImage U = cofibrationsOver S
    rw [hC₃]
    ext X Y f
    exact (contravariantCofibrations_iff (U.map f)).trans (cofibrations_iff f.left).symm
  have hW₂ : weakEquivalences (MarkedSSetOver S) = maximalMarkingEquivalences S := by
    change (weakEquivalences (Over S)).inverseImage U = maximalMarkingEquivalences S
    rw [hW₃]
    ext X Y f
    exact (maximalMarkingEquivalences_iff_contravariant f).symm
  have h : IsQuillenAdjunction (sharpOverAdjunction S) := {
    map_cofibration _ _ _ hf := hf
    map_trivialCofibration _ _ _ hf := hf }
  have hc : h.WeakEquivalenceCriterion := by
    intro X Y _ _ f
    rw [Adjunction.homEquiv_counit, weakEquivalence_iff, weakEquivalence_iff]
    change weakEquivalences (Over S) (U.map f) ↔
      weakEquivalences (Over S) (U.map f ≫ (sharpOverAdjunction S).counit.app Y)
    exact ((weakEquivalences (Over S)).cancel_right_of_respectsIso _ _).symm
  have hL := h.left_isEquivalence_iff_criterion.2 hc
  exact ⟨M₂, M₃, hC₂, hW₂, hC₃, hW₃, hF₃, h, hL, h.left_isEquivalence_iff_right.1 hL⟩

end

end HigherToposTheory.MarkedSSet
