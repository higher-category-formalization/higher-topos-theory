module

public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import all HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter4.QuillenTheoremA
public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
public import HigherToposTheory.Chapter4.RelativeColimitOverCone
public import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
public import HigherToposTheory.Chapter5.FilteredFiberLifting
public import HigherToposTheory.Chapter5.FilteredContractible
public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import HigherToposTheory.Chapter5.SmallQuasicategoryExhaustion
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import all HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.InnerAnodyneVertices
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.StrongFinality
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.Order.TransfiniteIteration

/-!
# Filtered sections and cofinal evaluation

[HTT Lemma 5.4.4.2, April 2017, printed pp. 432–433](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=450).
The strict interval identifies the comma objects of the enlarged diagram with
the outside comma objects in the relative left Kan extension. On an arbitrary
base, marked replacement transports the fiber hypotheses. Strict lift descent
then gives both conclusions on the original section space and evaluations.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (IsKappaSmall rightFibrations rightFibrations_le_innerFibrations sectionSpace
   sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial CategoryTheory.Prod

universe u v

section StrongLeftInverseLifts

open CategoryTheory Limits MonoidalCategory SSet MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}}

/-- Descend a lift of a monomorphism along a comparison with a strong left inverse.
The lift has the prescribed restriction and base map in the original Cartesian fibration. -/
theorem hasLift_of_strongLeftInverse
    {X Y U V : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p)
    (hq : IsCartesianFibration q)
    {f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q}
    {r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p}
    (hLeft : StronglyHomotopic (f ≫ r) (𝟙 _))
    {i : U ⟶ V} [Mono i] {a : U ⟶ X} {b : V ⟶ S} (sq : CommSq a i p b)
    {l : V ⟶ Y} (hl : i ≫ l = a ≫ f.left.hom) (hlq : l ≫ q = b) : sq.HasLift := by
  let E := MarkedSSetOver.mk (natural p hp) p
  let G := MarkedSSetOver.mk (natural q hq) q
  let Uo : Over S := Over.mk (i ≫ b)
  let Vo : Over S := Over.mk b
  let I : Uo ⟶ Vo := Over.homMk i rfl
  let M := (flatOver S).map I
  let a' : (flatOver S).obj Uo ⟶ E :=
    Over.homMk ((flatAdjunction.homEquiv U E.left).symm a)
      (hom_ext (show a ≫ p = i ≫ b from sq.w))
  let b' : (flatOver S).obj Vo ⟶ G :=
    Over.homMk ((flatAdjunction.homEquiv V G.left).symm l) (hom_ext hlq)
  have hComp : M ≫ b' = a' ≫ f := by
    apply Over.OverMorphism.ext
    apply hom_ext
    exact hl
  have hHomotopy : StronglyHomotopic (M ≫ (b' ≫ r)) a' := by
    obtain ⟨k, h₀, h₁⟩ := (stronglyHomotopic_iff_coherentIso _ _).1 hLeft
    apply (stronglyHomotopic_iff_coherentIso _ _).2
    refine ⟨k ≫ flatMapOverPrecomp a' E, ?_, ?_⟩
    · rw [← Category.assoc, h₀, vertex_precomp, ← Category.assoc, ← hComp, Category.assoc]
    · rw [← Category.assoc, h₁, vertex_precomp, Category.comp_id]
  have hM : cofibrations M.left := (cofibrations_iff _).2 (inferInstanceAs (Mono i))
  obtain ⟨d, hd⟩ := exists_extend_of_stronglyHomotopic M hM
    (rlp_markedAnodyne_naturalHom hp) a' (b' ≫ r) hHomotopy
  exact CommSq.HasLift.mk'
    ⟨d.left.hom, congrArg (fun k ↦ k.left.hom) hd, congrArg Hom.hom (Over.w d)⟩


end HigherToposTheory.MarkedSSet

end StrongLeftInverseLifts

namespace HigherToposTheory

open Set in
/-- Under the strict HTT power bound, all the subsets of size below `κ` of a
type of size below `τ` form a family of size below `τ`. -/
theorem HasSharpCardinalBound.hasCardinalLT_setCardinalLT {κ τ : Cardinal.{u}}
    [Fact τ.IsRegular] (h : HasSharpCardinalBound κ τ) (hlt : κ < τ)
    {X : Type u} (hX : HasCardinalLT X τ) :
    HasCardinalLT (CardinalDirectedPoset.SetCardinalLT κ X) τ := by
  classical
  have hIndex : HasCardinalLT (Iio κ) τ :=
    by
      change Cardinal.lift.{u} (Cardinal.mk (Iio κ)) < Cardinal.lift.{u+1} τ
      rw [Cardinal.lift_id'.{u, u+1}]
      exact (Cardinal.mk_Iio_le_lift κ).trans_lt (Cardinal.lift_lt.mpr hlt)
  have hMaps (b : Iio κ) : HasCardinalLT (b.1.out → X) τ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_arrow, Cardinal.mk_out]
    simpa only [Cardinal.lift_id] using
      h (Cardinal.mk X) ((hasCardinalLT_iff_cardinal_mk_lt _ _).mp hX) b.1 b.2
  let toSubset : (Σ b : Iio κ, b.1.out → X) →
      CardinalDirectedPoset.SetCardinalLT κ X := fun ⟨b, f⟩ ↦
    ⟨range f, ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (Cardinal.mk_out _ ▸ b.2)).of_surjective
      (rangeFactorization f) rangeFactorization_surjective⟩
  have hs : Function.Surjective toSubset := by
    intro A
    let f := Cardinal.outMkEquiv (α := (A : Set X))
    refine ⟨⟨⟨Cardinal.mk (A : Set X), (hasCardinalLT_iff_cardinal_mk_lt _ _).mp A.2⟩,
      fun x ↦ (f x).1⟩, ?_⟩
    apply Subtype.ext
    exact (f.surjective.range_comp Subtype.val).trans Subtype.range_coe
  exact (hasCardinalLT_sigma _ _ hIndex hMaps).of_surjective toSubset hs

end HigherToposTheory

namespace HigherToposTheory

open MarkedSSet in
set_option backward.isDefEq.respectTransparency false in
private theorem IsCocartesianFibration.exists_marked_based_extension_lifting
    {Y X B : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {j : X.op ⟶ B} [B.Quasicategory] (hj : innerAnodyneExtensions j) :
    ∃ (Z : SSet.{u}) (p : Z ⟶ B) (_ : IsCartesianFibration p)
      (hpj : IsCartesianFibration (pullback.snd p j))
      (a : MarkedSSetOver.mk (natural (opFunctor.map q) hq) (opFunctor.map q) ⟶
        MarkedSSetOver.mk (natural (pullback.snd p j) hpj) (pullback.snd p j))
      (w : a.left.hom ≫ pullback.snd p j = opFunctor.map q),
      (∀ x : (Δ[0] : SSet.{u}) ⟶ X.op,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap w x)) ∧
      ∀ {U V : SSet.{u}} {i : U ⟶ V} [Mono i] {f : U ⟶ Y} {g : V ⟶ X}
        (sq : CommSq f i q g) (l : V.op ⟶ Z),
        opFunctor.map i ≫ l = opFunctor.map f ≫ a.left.hom ≫ pullback.fst p j →
        l ≫ p = opFunctor.map g ≫ j → sq.HasLift := by
  let hqOp : IsCartesianFibration (opFunctor.map q) := hq
  obtain ⟨Z, p, hp, hpj, a, hFib⟩ := hqOp.exists_extension_of_innerAnodyne hj
  obtain ⟨r, hLeft, _⟩ := MarkedSSet.exists_strongInverse_of_vertexFibers hqOp hpj a hFib
  let w : a.left.hom ≫ pullback.snd p j = opFunctor.map q :=
    congrArg MarkedSSet.Hom.hom (Over.w a)
  refine ⟨Z, p, hp, hpj, a, w, hFib, ?_⟩
  intro U V i hi f g sq l hli hlp
  let F := SSet.opFunctor.{u}
  let : F.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have sqOp : CommSq (F.map f) (F.map i) (F.map q) (F.map g) := sq.map F
  let l' : V.op ⟶ pullback p j := pullback.lift l (F.map g) hlp
  have hLeft' : F.map i ≫ l' = F.map f ≫ a.left.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, show l' ≫ pullback.fst p j = l from pullback.lift_fst _ _ _,
        Category.assoc]
      exact hli
    · rw [Category.assoc, show l' ≫ pullback.snd p j = F.map g from pullback.lift_snd _ _ _,
        Category.assoc, w]
      exact sqOp.w.symm
  have hRight' : l' ≫ pullback.snd p j = F.map g := pullback.lift_snd _ _ _
  let : Mono (F.map i) := inferInstance
  obtain ⟨k⟩ := (MarkedSSet.hasLift_of_strongLeftInverse hqOp hpj hLeft sqOp
    hLeft' hRight').exists_lift
  refine CommSq.HasLift.mk' ⟨F.preimage k.l, ?_, ?_⟩
  · apply F.map_injective
    rw [F.map_comp, F.map_preimage]
    exact k.fac_left
  · apply F.map_injective
    rw [F.map_comp, F.map_preimage]
    exact k.fac_right

/-- Given a coCartesian fibration over an arbitrary simplicial set, extend its
Cartesian dual along an inner anodyne replacement of the opposite base. Every
lift in the extended fibration of the image of an original monomorphic square
has a strict counterpart in the original fibration. -/
theorem IsCocartesianFibration.exists_based_extension_lifting
    {Y X B : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {j : X.op ⟶ B} [B.Quasicategory] (hj : innerAnodyneExtensions j) :
    ∃ (Z : SSet.{u}) (p : Z ⟶ B) (_ : IsCartesianFibration p)
      (a : Y.op ⟶ pullback p j) (w : a ≫ pullback.snd p j = opFunctor.map q),
      (∀ x : (Δ[0] : SSet.{u}) ⟶ X.op,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap w x)) ∧
      ∀ {U V : SSet.{u}} {i : U ⟶ V} [Mono i] {f : U ⟶ Y} {g : V ⟶ X}
        (sq : CommSq f i q g) (l : V.op ⟶ Z),
        opFunctor.map i ≫ l = opFunctor.map f ≫ a ≫ pullback.fst p j →
        l ≫ p = opFunctor.map g ≫ j → sq.HasLift := by
  obtain ⟨Z, p, hp, _, a, w, hFib, hLift⟩ := hq.exists_marked_based_extension_lifting hj
  exact ⟨Z, p, hp, a.left.hom, w, hFib, hLift⟩

/-- The base used by the based lifting comparison can be chosen `τ`-small
whenever the original base is `τ`-small and `τ` is regular and uncountable. -/
theorem isKappaSmall_smallQuasicategoryReplacement_op {X : SSet.{u}} {τ : Cardinal.{v}}
    (hτ : τ.IsRegular) (hωτ : Cardinal.aleph0 < τ) (hX : IsKappaSmall X τ) :
    IsKappaSmall (smallQuasicategoryReplacement X.op) τ := by
  apply isKappaSmall_smallQuasicategoryReplacement hτ hωτ
  let map (x : X.op.N) : X.N := SSet.N.mk (SSet.opObjEquiv x.simplex)
    ((SSet.opObjEquiv_mem_nonDegenerate_iff X x.simplex).2 x.nonDegenerate)
  refine hX.of_injective map ?_
  intro a b h
  obtain ⟨n, a, rfl⟩ := a.mk_surjective
  obtain ⟨m, b, rfl⟩ := b.mk_surjective
  obtain rfl : n = m := congrArg (fun z : X.N ↦ z.dim) h
  have hab := (SSet.N.ext_iff _ _).1 h
  have hab' := (SSet.S.ext_iff (SSet.opObjEquiv a.val) (SSet.opObjEquiv b.val)).1 hab
  exact congrArg (fun s : X.op.nonDegenerate n ↦ SSet.N.mk s.val s.property)
    (Subtype.ext (SSet.opObjEquiv.injective hab'))

open PointwiseKanExtension

/-- The fiber colimit hypothesis in HTT 5.4.4.2, formulated on the strict fibers. -/
def AdmitsSmallFilteredFiberColimits {Y X : SSet.{u}} (q : Y ⟶ X) (κ τ : Cardinal.{v}) : Prop :=
  ∀ {D : SSet.{u}}, IsKappaSmall D τ → IsKappaFiltered D κ →
    ∀ (s : (Δ[0] : SSet.{u}) ⟶ X) (a : D ⟶ pullback q s),
      ∃ c : simplicialRightCone D ⟶ pullback q s,
        simplicialRightConeDiagram.app D ≫ c = a ∧ IsColimitDiagram c

/-- The transport hypothesis in HTT 5.4.4.2. The transporting map comes from
coCartesian sections of the pullback along the actual base edge. -/
def PreservesSmallFilteredFiberColimits {Y X : SSet.{u}} (q : Y ⟶ X) (κ τ : Cardinal.{v}) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
    ∃ t : RelativeColimitEdgeTransport.Transport q e (𝟙 _),
      ∀ {D : SSet.{u}}, IsKappaSmall D τ → IsKappaFiltered D κ →
        ∀ c : simplicialRightCone D ⟶ RelativeColimitEdgeTransport.endpointFiber q e 1,
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram)

set_option backward.isDefEq.respectTransparency false in
/-- Lift the original source of an interval if its outside comma objects are
small and filtered. Both the prescribed source map and the map from the entire
interval to the base are retained strictly. -/
theorem exists_filtered_interval_lift
    {A B Y X : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [X.Quasicategory]
    (b : A ⟶ B) {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{v}} (hcolim : AdmitsSmallFilteredFiberColimits q κ τ)
    (htrans : PreservesSmallFilteredFiberColimits q κ τ)
    (G : (cocartesianIntervalCorrespondence b).total ⟶ X)
    (f : A ⟶ Y)
    (w : f ≫ q = (cocartesianIntervalCorrespondence b).sourceInclusion ≫ G)
    (hlinks : ∀ x : OutsideVertex (LeftKanExtension.zeroVertices
        (cocartesianIntervalCorrespondence b).projection),
      let P := LeftKanExtension.zeroVertices (cocartesianIntervalCorrespondence b).projection
      IsKappaSmall (commaLink P x.val) τ ∧ IsKappaFiltered (commaLink P x.val) κ) :
    ∃ F : (cocartesianIntervalCorrespondence b).total ⟶ Y,
      (cocartesianIntervalCorrespondence b).sourceInclusion ≫ F = f ∧ F ≫ q = G := by
  classical
  let M := cocartesianIntervalCorrespondence b
  let P := LeftKanExtension.zeroVertices M.projection
  let s := asIso M.source ≪≫ LeftKanExtension.zeroFiberIsoFullSubcategory M.projection
  have hs : s.hom ≫ (fullSubcategory M.total P).ι = M.sourceInclusion := by
    simp [s, P, IntervalCorrespondence.sourceInclusion]
  have hw : s.inv ≫ f ≫ q = (fullSubcategory M.total P).ι ≫ G := by
    rw [w, ← hs, Category.assoc s.hom, Iso.inv_hom_id_assoc]
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  have h (x : OutsideVertex P) : ∃ c : simplicialRightCone (commaLink P x.val) ⟶ Y,
      IsRelativeCommaColimit P (s.inv ≫ f) q G c := by
    have hx : IsKappaSmall (commaLink P x.val) τ ∧ IsKappaFiltered (commaLink P x.val) κ :=
      hlinks x
    let a : commaLink P x.val ⟶ Y :=
      linkProjection (fullSubcategory M.total P).ι (SSet.yonedaEquiv.symm x.val) ≫ (s.inv ≫ f)
    have hbase : linkProjection (fullSubcategory M.total P).ι (SSet.yonedaEquiv.symm x.val) ≫
        (s.inv ≫ f) ≫ q =
        simplicialJoinInl (commaLink P x.val) (Δ[0] : SSet.{u}) ≫ inducedCommaCone P G x.val := by
      rw [Category.assoc s.inv, hw, inducedCommaCone, linkEvaluation_inl_assoc]
    have hbase' : a ≫ q =
        simplicialJoinInl (commaLink P x.val) (Δ[0] : SSet.{u}) ≫ inducedCommaCone P G x.val :=
      (Category.assoc _ _ _).trans hbase
    obtain ⟨c, hpref, hbase, hc⟩ := exists_relativeColimitDiagram_over_cone hq
      (hcolim hx.1 hx.2) (fun e ↦ by
        obtain ⟨t, ht⟩ := htrans e
        exact ⟨t, ht hx.1 hx.2⟩) a _ hbase'
    exact ⟨c, ⟨hpref, hbase, (isRelativeColimitDiagram_iff_rlp q c).2
      ((HigherToposTheory.isRelativeColimitDiagram_iff_shared q c).1 hc)⟩⟩
  choose c hc using h
  obtain ⟨F, hF, hFq, _⟩ := exists_strictExtension_of_outsideRelativeCommaColimits
    P (s.inv ≫ f) q G (IsCocartesianFibration.categoricalFibrations hq)
    ((Category.assoc _ _ _).trans hw) c hc
  refine ⟨F, ?_, hFq⟩
  rw [← hs, Category.assoc, hF, Iso.hom_inv_id_assoc]

/-- The image of a link under a map of its source diagrams over the same base. -/
noncomputable def filteredSectionsLinkMap {A B X : SSet.{u}} {a : A ⟶ X} {b : B ⟶ X}
    {k : A ⟶ B} (w : k ≫ b = a) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    relativeLink a x ⟶ relativeLink b x :=
  pullback.lift (pullback.fst _ _) (linkProjection a x ≫ k) (by
    rw [Category.assoc, w, pullback.condition])

/-- A single successor step in the enlargement of a source diagram.
Every specified `τ`-small family of cones on `τ`-small diagrams in its actual
comma objects extends in a common `τ`-small subcomplex of the original total
space. The lifts preserve the original comma data and each prescribed base
cone. The base is an arbitrary simplicial set. -/
theorem exists_small_subcomplex_with_relativeLink_cones
    {Y X : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (A : Y.Subcomplex) (hA : IsKappaSmall A.toSSet τ)
    {J : Type*} (hJ : HasCardinalLT J τ) (D : J → SSet.{u})
    (hD : ∀ j, IsKappaSmall (D j) τ)
    (x : J → ((Δ[0] : SSet.{u}) ⟶ X))
    (d : ∀ j, D j ⟶ relativeLink (A.ι ≫ q) (x j))
    (c : ∀ j, simplicialRightCone (D j) ⟶ simplicialOvercategory (x j))
    (hc : ∀ j, simplicialRightConeDiagram.app (D j) ≫ c j = d j ≫ pullback.fst _ _) :
    ∃ (B : Y.Subcomplex) (hAB : A ≤ B), IsKappaSmall B.toSSet τ ∧
      ∀ j, ∃ e : simplicialRightCone (D j) ⟶ relativeLink (B.ι ≫ q) (x j),
        simplicialRightConeDiagram.app (D j) ≫ e =
          d j ≫ filteredSectionsLinkMap
            (k := SSet.Subcomplex.homOfLE hAB) (by simp) (x j) ∧
        e ≫ pullback.fst _ _ = c j := by
  classical
  let : Fact τ.IsRegular := ⟨hτ⟩
  have lifts (j : J) : ∃ g : simplicialRightCone (D j) ⟶ Y,
      simplicialRightConeDiagram.app (D j) ≫ g = d j ≫ linkProjection _ _ ≫ A.ι ∧
      g ≫ q = c j ≫ simplicialOvercategoryProjection (x j) := by
    have sq : CommSq (d j ≫ linkProjection _ _ ≫ A.ι)
        (simplicialRightConeDiagram.app (D j)) q
        (c j ≫ simplicialOvercategoryProjection (x j)) := ⟨by
      rw [← Category.assoc (simplicialRightConeDiagram.app (D j)), hc j]
      simp only [Category.assoc, linkProjection, pullback.condition]⟩
    obtain ⟨l⟩ := ((hasLiftingProperty_simplicialRightCone_of_isKappaFiltered_fibers
      hq hfib (hD j)).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  choose g hg hbase using lifts
  let R : J → Y.Subcomplex := fun j ↦ SSet.Subcomplex.range (g j)
  let B := A ⊔ ⨆ j, R j
  have hAB : A ≤ B := le_sup_left
  have hRB (j) : R j ≤ B := (le_iSup R j).trans le_sup_right
  have hR (j) : IsKappaSmall (R j).toSSet τ := by
    have hp : IsKappaSmall (Δ[0] : SSet.{u}) τ :=
      hasCardinalLT_of_finite _ _ hτ.aleph0_le
    exact hasCardinalLT_nonDegenerate_of_epi (SSet.Subcomplex.toRange (g j))
      (IsKappaSmall.join hτ.aleph0_le (hD j) hp)
  have hUnion : IsKappaSmall (⨆ j, R j : Y.Subcomplex).toSSet τ :=
    IsKappaSmall.iSup R hJ hR
  let stages : Bool → Y.Subcomplex := fun b ↦ cond b A (⨆ j, R j)
  have hstages : (⨆ b, stages b) = B := by simp [stages, iSup_bool_eq, B]
  have hB : IsKappaSmall B.toSSet τ := by
    rw [← hstages]
    exact IsKappaSmall.iSup stages (hasCardinalLT_of_finite _ _ hτ.aleph0_le)
      (by intro b; cases b; exacts [hUnion, hA])
  refine ⟨B, hAB, hB, fun j ↦ ?_⟩
  let k := SSet.Subcomplex.lift (g j) (hRB j)
  let e : simplicialRightCone (D j) ⟶ relativeLink (B.ι ≫ q) (x j) :=
    pullback.lift (c j) k (by
      rw [← Category.assoc k, show k ≫ B.ι = g j from SSet.Subcomplex.lift_ι _ _, hbase j])
  refine ⟨e, ?_, pullback.lift_fst _ _ _⟩
  apply pullback.hom_ext
  · simp only [e, Category.assoc, pullback.lift_fst, filteredSectionsLinkMap, hc j]
  · apply (cancel_mono B.ι).1
    simp [e, k, Category.assoc, filteredSectionsLinkMap, hg j, linkProjection]

/-- Count the small subcomplexes by their sets of nondegenerate simplices.
The exponent bound is the strict power hypothesis from HTT 5.4.4.2. -/
theorem hasCardinalLT_small_subcomplexes {A : SSet.{u}} {κ τ : Cardinal.{u}}
    [Fact τ.IsRegular] (hκτ : κ < τ) (hsharp : HasSharpCardinalBound κ τ)
    (hA : IsKappaSmall A τ) : HasCardinalLT {C : A.Subcomplex // IsKappaSmall C.toSSet κ} τ := by
  let P (C : A.Subcomplex) : Set A.N := {s | s.subcomplex ≤ C}
  have hP (C : A.Subcomplex) (hC : IsKappaSmall C.toSSet κ) : HasCardinalLT (P C) κ := by
    let f (s : C.toSSet.N) : P C :=
      ⟨SSet.N.mk (C.ι.app _ s.simplex)
        ((SSet.nonDegenerate_iff_of_mono C.ι s.simplex).2 s.nonDegenerate),
        (SSet.Subcomplex.ofSimplex_le_iff _ C).2 s.simplex.property⟩
    apply hC.of_surjective f
    intro s
    obtain ⟨n, y, hy⟩ := s.val.mk_surjective
    have hs := s.property
    change s.val.subcomplex ≤ C at hs
    rw [hy] at hs
    have hyC : y.val ∈ C.obj (op ⦋n⦌) := (SSet.Subcomplex.ofSimplex_le_iff _ C).1 hs
    let yC : C.toSSet _⦋n⦌ := ⟨y.val, hyC⟩
    exact ⟨SSet.N.mk yC ((SSet.nonDegenerate_iff_of_mono C.ι yC).1 y.property),
      Subtype.ext hy.symm⟩
  apply (hsharp.hasCardinalLT_setCardinalLT hκτ hA).of_injective
    (fun C ↦ ⟨P C.val, hP C.val C.property⟩)
  intro C D h
  have he : P C.val = P D.val := congrArg Subtype.val h
  apply Subtype.ext
  apply le_antisymm
  · rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
    intro n s hs
    exact (SSet.Subcomplex.ofSimplex_le_iff _ _).1
      (he ▸ (show SSet.N.mk s.val s.property ∈ P C.val from
        (SSet.Subcomplex.ofSimplex_le_iff _ _).2 hs) :
        SSet.N.mk s.val s.property ∈ P D.val)
  · rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
    intro n s hs
    exact (SSet.Subcomplex.ofSimplex_le_iff _ _).1
      (he.symm ▸ (show SSet.N.mk s.val s.property ∈ P D.val from
        (SSet.Subcomplex.ofSimplex_le_iff _ _).2 hs) :
        SSet.N.mk s.val s.property ∈ P C.val)

private theorem hasCardinalLT_degree {K : SSet.{u}} {τ : Cardinal.{u}}
    [Fact τ.IsRegular] (hτ : Cardinal.aleph0 ≤ τ) (hK : IsKappaSmall K τ) (n : ℕ) :
    HasCardinalLT (K _⦋n⦌) τ := by
  let T (s : K.N) := ⦋n⦌ ⟶ ⦋s.dim⦌
  refine (hasCardinalLT_sigma T τ hK (fun _ ↦ hasCardinalLT_of_finite _ _ hτ)).of_surjective
    (fun z ↦ K.map z.2.op z.1.simplex) (fun x ↦ ?_)
  obtain ⟨m, f, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, f⟩, hy.symm⟩

/-- The strict comma simplicial set over a vertex is small at any uncountable
regular cardinal at which both input simplicial sets are small. -/
theorem isKappaSmall_relativeLink_vertex {K X : SSet.{u}} {τ : Cardinal.{u}}
    [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ)
    (hK : IsKappaSmall K τ) (hX : IsKappaSmall X τ)
    (f : K ⟶ X) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    IsKappaSmall (relativeLink f x) τ := by
  have hdeg (n : ℕ) : HasCardinalLT ((relativeLink f x) _⦋n⦌) τ := by
    let encode : ((simplicialOvercategory x) _⦋n⦌) → X _⦋n + 1⦌ := fun z ↦
      SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
        (simplicialOvercategoryHomEquiv x _ (SSet.yonedaEquiv.symm z)).val)
    have hencode : Function.Injective encode := by
      intro a b h
      apply SSet.yonedaEquiv.symm.injective
      apply (simplicialOvercategoryHomEquiv x _).injective
      apply Subtype.ext
      exact (cancel_epi (simplicialJoinStdIso n 0).inv).1 (SSet.yonedaEquiv.injective h)
    have hover := (hasCardinalLT_degree hτ.le hX (n + 1)).of_injective encode hencode
    let ev := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
    have pb := (IsPullback.of_hasPullback (simplicialOvercategoryProjection x) f).map ev
    refine (hasCardinalLT_prod hτ.le hover (hasCardinalLT_degree hτ.le hK n)).of_injective
      (fun z ↦ ((pullback.fst (simplicialOvercategoryProjection x) f).app _ z,
        (pullback.snd (simplicialOvercategoryProjection x) f).app _ z)) ?_
    intro a b h
    exact Types.ext_of_isPullback pb (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hNat : HasCardinalLT ℕ τ := by simpa [HasCardinalLT] using hτ
  refine (hasCardinalLT_sigma _ τ hNat hdeg).of_injective
    (fun z : (relativeLink f x).N ↦ ⟨z.dim, z.simplex⟩) ?_
  intro a b h
  obtain ⟨n, a, rfl⟩ := a.mk_surjective
  obtain ⟨m, b, rfl⟩ := b.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : (relativeLink f x).nonDegenerate n ↦ SSet.N.mk z.val z.property)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

/-- A successor step that covers every `κ`-small diagram in every strict comma
object of the current stage. It uses the literal power bound to count small
subcomplexes and preserves the diagrams over the original quasicategory base. -/
theorem exists_small_subcomplex_with_all_relativeLink_cones
    {Y X : SSet.{u}} [X.Quasicategory] {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hX : IsKappaSmall X τ) (A : Y.Subcomplex) (hA : IsKappaSmall A.toSSet τ) :
    ∃ (B : Y.Subcomplex) (hAB : A ≤ B), IsKappaSmall B.toSSet τ ∧
      ∀ (x : X _⦋0⦌) {D : SSet.{u}} (_ : IsKappaSmall D κ)
        (d : D ⟶ relativeLink (A.ι ≫ q) (SSet.const x : Δ[0] ⟶ X)),
        ∃ e : simplicialRightCone D ⟶ relativeLink (B.ι ≫ q) (SSet.const x : Δ[0] ⟶ X),
          simplicialRightConeDiagram.app D ≫ e =
            d ≫ filteredSectionsLinkMap (k := SSet.Subcomplex.homOfLE hAB) (by simp)
              (SSet.const x) := by
  classical
  let : Fact τ.IsRegular := ⟨hτ⟩
  let v (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let L (x : X _⦋0⦌) := relativeLink (A.ι ≫ q) (v x)
  let T (x : X _⦋0⦌) := {C : (L x).Subcomplex // IsKappaSmall C.toSSet κ}
  let J := Σ x, T x
  let D (j : J) : SSet.{u} := j.2.val.toSSet
  have hJ : HasCardinalLT J τ :=
    hasCardinalLT_sigma T τ hX.vertices fun x ↦
      hasCardinalLT_small_subcomplexes hκτ hsharp
        (isKappaSmall_relativeLink_vertex (hκ.aleph0_le.trans_lt hκτ) hA hX _ (v x))
  let d (j : J) : D j ⟶ L j.1 := j.2.val.ι
  have cones (j : J) : ∃ c : simplicialRightCone (D j) ⟶ simplicialOvercategory (v j.1),
      simplicialRightConeDiagram.app (D j) ≫ c = d j ≫ pullback.fst _ _ := by
    let e := simplicialOvercategoryIsoShared (v j.1)
    let : (LeanFormalizations.Quasicategories.leftJoinExtensions (v j.1)).Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions (v j.1)
    have h := (isKappaFiltered_iff_of_iso e τ).2
      (isKappaFiltered_of_isFinal hτ _ (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity j.1))
    exact h.2.2 (j.2.property.of_le hκτ.le) _
  choose c hc using cones
  obtain ⟨B, hAB, hB, hLift⟩ := exists_small_subcomplex_with_relativeLink_cones
    hq hτ hfib A hA hJ D (fun j ↦ j.2.property.of_le hκτ.le) (fun j ↦ v j.1) d c hc
  refine ⟨B, hAB, hB, fun x K hK a ↦ ?_⟩
  let C := SSet.Subcomplex.range a
  let j : J := ⟨x, C, hasCardinalLT_nonDegenerate_of_epi (SSet.Subcomplex.toRange a) hK⟩
  obtain ⟨e, he, _⟩ := hLift j
  refine ⟨simplicialRightConeFunctor.map (SSet.Subcomplex.toRange a) ≫ e, ?_⟩
  have hn := (simplicialRightConeDiagram.naturality (SSet.Subcomplex.toRange a)).symm
  rw [← Category.assoc, hn, Category.assoc, he]
  change SSet.Subcomplex.toRange a ≫ (SSet.Subcomplex.range a).ι ≫ _ = _
  rw [← Category.assoc, SSet.Subcomplex.toRange_ι]

set_option backward.isDefEq.respectTransparency false in
/-- Enlarge a small subcomplex of the total quasicategory so that all of its
strict comma objects over the original base are small and `κ`-filtered. -/
theorem exists_small_subcomplex_with_filtered_relativeLinks
    {Y X : SSet.{u}} [X.Quasicategory] {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hX : IsKappaSmall X τ) (A : Y.Subcomplex) (hA : IsKappaSmall A.toSSet τ) :
    ∃ B : Y.Subcomplex, A ≤ B ∧ IsKappaSmall B.toSSet τ ∧ B.toSSet.Quasicategory ∧
      ∀ x : X _⦋0⦌, IsKappaSmall (relativeLink (B.ι ≫ q) (SSet.const x : Δ[0] ⟶ X)) τ ∧
        IsKappaFiltered (relativeLink (B.ι ≫ q) (SSet.const x : Δ[0] ⟶ X)) κ := by
  classical
  let : Fact κ.IsRegular := ⟨hκ⟩
  let : Fact τ.IsRegular := ⟨hτ⟩
  let : InnerFibration q := (innerFibration_iff q).2 ((isCocartesianFibration_iff_shared q).1 hq).1
  let : Y.Quasicategory := quasicategory_of_innerFibration q
  have hωτ := hκ.aleph0_le.trans_lt hκτ
  have enlarge (C : Y.Subcomplex) (hC : IsKappaSmall C.toSSet τ) :
      ∃ (E : Y.Subcomplex) (hCE : C ≤ E),
        IsKappaSmall E.toSSet τ ∧ E.toSSet.Quasicategory ∧
        ∀ (x : X _⦋0⦌) {D : SSet.{u}} (_ : IsKappaSmall D κ)
          (d : D ⟶ relativeLink (C.ι ≫ q) (SSet.const x : Δ[0] ⟶ X)),
          ∃ e : simplicialRightCone D ⟶ relativeLink (E.ι ≫ q) (SSet.const x : Δ[0] ⟶ X),
            simplicialRightConeDiagram.app D ≫ e =
              d ≫ filteredSectionsLinkMap (k := SSet.Subcomplex.homOfLE hCE) (by simp)
                (SSet.const x) := by
    obtain ⟨C', hCC', hC', h⟩ :=
      exists_small_subcomplex_with_all_relativeLink_cones hq hκ hτ hκτ hsharp hfib hX C hC
    obtain ⟨E, hC'E, hE, hEq⟩ := exists_isKappaSmall_quasicategory_subcomplex hτ hωτ C' hC'
    refine ⟨E, hCC'.trans hC'E, hE, hEq, fun x D hD d ↦ ?_⟩
    obtain ⟨e, he⟩ := h x hD d
    let m := filteredSectionsLinkMap
      (k := SSet.Subcomplex.homOfLE hC'E) (by simp : _ ≫ (E.ι ≫ q) = C'.ι ≫ q)
      (SSet.const x : Δ[0] ⟶ X)
    refine ⟨e ≫ m, ?_⟩
    rw [← Category.assoc, he]
    apply pullback.hom_ext
    · simp [m, filteredSectionsLinkMap, Category.assoc]
    · apply (cancel_mono E.ι).1
      simp [m, filteredSectionsLinkMap, Category.assoc, linkProjection]
  let J := κ.ord.ToType
  have : Nonempty J := Cardinal.nonempty_ord_toType hκ.ne_zero
  let : OrderBot J := WellFoundedLT.toOrderBot J
  let : NoMaxOrder J := Cardinal.noMaxOrder hκ.aleph0_le
  let next (C : Y.Subcomplex) :=
    if h : IsKappaSmall C.toSSet τ then (enlarge C h).choose else C
  have hnext (C) : C ≤ next C := by
    by_cases h : IsKappaSmall C.toSSet τ
    · simpa only [next, dite_eq_left h] using (enlarge C h).choose_spec.choose
    · simp [next, h]
  let stage (j : J) := supTransfiniteIterate next j A
  have hmono : Monotone stage := supTransfiniteIterate_monotone _ hnext
  have hJ : HasCardinalLT J τ := by simpa [J, hasCardinalLT_iff_cardinal_mk_lt] using hκτ
  have hsmall (j : J) : IsKappaSmall (stage j).toSSet τ := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj => simpa [stage, hj.eq_bot] using hA
    | succ j hj ih =>
      simpa only [stage, supTransfiniteIterate_succ_of_not_isMax _ _ hj, next, dite_eq_left ih] using
        (enlarge (stage j) ih).choose_spec.choose_spec.1
    | isSuccLimit j hj ih =>
      rw [show stage j = ⨆ k : Set.Iio j, stage k from supTransfiniteIterate_limit _ _ hj]
      exact IsKappaSmall.iSup _ (hJ.of_injective Subtype.val Subtype.val_injective)
        (fun k ↦ ih k k.property)
  let B : Y.Subcomplex := ⨆ j, stage j
  have hB := IsKappaSmall.iSup stage hJ hsmall
  have hst (j : J) : stage (Order.succ j) = (enlarge (stage j) (hsmall j)).choose := by
    refine (supTransfiniteIterate_succ next A j).trans ?_
    exact dite_eq_left (hsmall j)
  have hsuccq (j : J) : (stage (Order.succ j)).toSSet.Quasicategory :=
    (hst j).symm ▸ (enlarge (stage j) (hsmall j)).choose_spec.choose_spec.2.1
  let F := hmono.functor
  let c := Preorder.colimitCoconeOfIsLUB F (isLUB_iSup (f := stage))
  have hcolim := isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit
  have hBq : B.toSSet.Quasicategory := by
    constructor
    intro n i f hi₀ hiₙ
    let : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    let : IsCardinalFiltered J Cardinal.aleph0.{u} :=
      IsCardinalFiltered.of_le J hκ.aleph0_le
    obtain ⟨j, g, hg⟩ := LeanFormalizations.Quasicategories.exists_factor_of_isKappaSmall hcolim
      (hasCardinalLT_of_finite _ _ le_rfl) f
    let : (stage (Order.succ j)).toSSet.Quasicategory := hsuccq j
    let t := SSet.Subcomplex.homOfLE (hmono (Order.le_succ j))
    obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling hi₀ hiₙ (g ≫ t)
    refine ⟨l ≫ SSet.Subcomplex.homOfLE (le_iSup stage (Order.succ j)), ?_⟩
    change g ≫ SSet.Subcomplex.homOfLE (le_iSup stage j) = f at hg
    rw [← hg, ← Category.assoc, ← hl, Category.assoc]
    exact congrArg (g ≫ ·) (SSet.Subcomplex.homOfLE_comp _ _).symm
  refine ⟨B, by simpa [stage] using le_iSup stage (⊥ : J), hB, hBq, fun x ↦ ?_⟩
  let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  refine ⟨isKappaSmall_relativeLink_vertex hωτ hB hX _ v, ?_, hκ, fun K hK d ↦ ?_⟩
  · let : B.toSSet.Quasicategory := hBq
    let r := simplicialOvercategoryProjection v
    let hr : rightFibrations r := (isRightFibration_iff_rightFibrations r).1
      (isRightFibration_simplicialOvercategoryProjection v)
    let : InnerFibration (pullback.snd r (B.ι ≫ q)) :=
      (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _
        (rightFibrations.of_isPullback (IsPullback.of_hasPullback r (B.ι ≫ q)) hr))
    exact quasicategory_of_innerFibration (pullback.snd r (B.ι ≫ q))
  · obtain ⟨j, a, ha⟩ := LeanFormalizations.Quasicategories.exists_factor_of_isKappaSmall hcolim hK
      (d ≫ linkProjection _ v)
    let t : (stage j).toSSet ⟶ B.toSSet := SSet.Subcomplex.homOfLE (le_iSup stage j)
    change a ≫ t = d ≫ linkProjection _ v at ha
    let a' : K ⟶ relativeLink ((stage j).ι ≫ q) v :=
      pullback.lift (d ≫ pullback.fst _ _) a (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, ← ha, Category.assoc]
        change a ≫ t ≫ B.ι ≫ q = a ≫ (stage j).ι ≫ q
        rw [SSet.Subcomplex.homOfLE_ι_assoc])
    let E := (enlarge (stage j) (hsmall j)).choose
    have hEB : E ≤ B := by
      change (enlarge (stage j) (hsmall j)).choose ≤ B
      rw [← hst j]
      exact le_iSup stage (Order.succ j)
    obtain ⟨e, he⟩ := (enlarge (stage j) (hsmall j)).choose_spec.choose_spec.2.2 x hK a'
    let m : relativeLink (E.ι ≫ q) v ⟶ relativeLink (B.ι ≫ q) v :=
      filteredSectionsLinkMap (k := SSet.Subcomplex.homOfLE hEB) (by simp) v
    refine ⟨e ≫ m, ?_⟩
    rw [← Category.assoc, he]
    apply pullback.hom_ext
    · change ((a' ≫ filteredSectionsLinkMap _ v) ≫ m) ≫ pullback.fst _ _ =
        d ≫ pullback.fst _ _
      simp [m, a', filteredSectionsLinkMap, Category.assoc]
    · apply (cancel_mono B.ι).1
      rw [← ha]
      change ((a' ≫ filteredSectionsLinkMap _ v) ≫ m) ≫ pullback.snd _ _ ≫ B.ι =
        ((a : K ⟶ (stage j).toSSet) ≫ t) ≫ B.ι
      simp [m, a', filteredSectionsLinkMap, Category.assoc, linkProjection]
      change (a : K ⟶ (stage j).toSSet) ≫
        SSet.Subcomplex.homOfLE ((enlarge (stage j) (hsmall j)).choose_spec.choose) ≫ E.ι =
          a ≫ t ≫ B.ι
      rw [SSet.Subcomplex.homOfLE_ι, show t ≫ B.ι = (stage j).ι from
        SSet.Subcomplex.homOfLE_ι _]
      rfl

/-- The section part of the argument reduces to a relative cone lift on the
product with the original base. -/
theorem isKappaFiltered_sections_of_product_cone_lifts
    {Y X : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (h : ∀ {D : SSet.{u}}, IsKappaSmall D τ →
      ∀ (f : X ⊗ D ⟶ Y), f ≫ q = fst X D →
        ∃ F : X ⊗ simplicialRightCone D ⟶ Y,
          (X ◁ simplicialRightConeDiagram.app D) ≫ F = f ∧ F ≫ q = fst _ _) :
    IsKappaFiltered (sectionSpace q (𝟙 X)) τ := by
  let : InnerFibration q := (innerFibration_iff q).2 ((isCocartesianFibration_iff_shared q).1 hq).1
  refine ⟨quasicategory_sectionSpace_of_innerFibration q (𝟙 X), hτ, fun D hD f ↦ ?_⟩
  let f' := sectionSpaceHomEquiv q (𝟙 X) D f
  obtain ⟨F, hF, hqF⟩ := h hD f'.val (f'.property.trans (Category.comp_id _))
  let e := sectionSpaceHomEquiv q (𝟙 X) (simplicialRightCone D)
  let g := e.symm ⟨F, hqF.trans (Category.comp_id _).symm⟩
  refine ⟨g, (sectionSpaceHomEquiv q (𝟙 X) D).injective (Subtype.ext ?_)⟩
  rw [sectionSpaceHomEquiv_comp_parameter]
  change (X ◁ simplicialRightConeDiagram.app D) ≫ (e g).val = f'.val
  rw [show (e g).val = F from congrArg Subtype.val (e.apply_symm_apply _)]
  exact hF

set_option backward.isDefEq.respectTransparency false in
/-- A finite cone-lifting criterion for cofinality of the original evaluator.
The extension must retain both the original section family and its cone
from the prescribed strict-fiber vertex. -/
theorem isCofinal_strictFiberSectionEvaluation_of_cone_lifts
    {Y X : SSet.{u}} {q : Y ⟶ X} (hq : IsCocartesianFibration q) (x : X _⦋0⦌)
    (h : let P := (Δ[0] : SSet.{u})
         let C := sectionSpace q (𝟙 X)
         let E := pullback q (SSet.const x : P ⟶ X)
         let ev := strictFiberSectionEvaluation q x
         ∀ (y : E _⦋0⦌) {D : SSet.{u}}, D.Finite → ∀ (f : D ⟶ C)
           (a : simplicialJoin P D ⟶ E),
           simplicialJoinInl P D ≫ a = SSet.const y →
           simplicialJoinInr P D ≫ a = f ≫ ev →
           ∃ (F : simplicialRightCone D ⟶ C) (b : simplicialJoin P (simplicialRightCone D) ⟶ E),
             simplicialRightConeDiagram.app D ≫ F = f ∧
             simplicialJoinBifunctor.map (𝟙 P ×ₘ simplicialRightConeDiagram.app D) ≫ b = a ∧
             simplicialJoinInl P _ ≫ b = SSet.const y ∧ simplicialJoinInr P _ ≫ b = F ≫ ev) :
    IsCofinal (strictFiberSectionEvaluation q x) := by
  let P := (Δ[0] : SSet.{u})
  let E := pullback q (SSet.const x : P ⟶ X)
  let ev := strictFiberSectionEvaluation q x
  let : InnerFibration q := (innerFibration_iff q).2 ((isCocartesianFibration_iff_shared q).1 hq).1
  let : E.Quasicategory := quasicategory_of_innerFibration (pullback.snd q (SSet.const x : P ⟶ X))
  apply (isCofinal_iff_isWeaklyContractible_pullback ev).2
  intro y
  let v : P ⟶ E := SSet.const y
  apply isWeaklyContractible_of_extend_simplicialRightCone
  intro D hD t
  let f := t ≫ pullback.fst ev (simplicialUndercategoryProjection v)
  let u := t ≫ pullback.snd ev (simplicialUndercategoryProjection v)
  let a := simplicialUndercategoryHomEquiv v D u
  have hproj : u ≫ simplicialUndercategoryProjection v = f ≫ ev := by
    simp only [u, f, Category.assoc, pullback.condition]
  obtain ⟨F, b, hF, hb, hleft, hright⟩ := h y hD f a.val a.property
    ((simplicialUndercategoryProjection_homEquiv v u).symm.trans hproj)
  let b' := (simplicialUndercategoryHomEquiv v (simplicialRightCone D)).symm ⟨b, hleft⟩
  have he : F ≫ ev = b' ≫ simplicialUndercategoryProjection v := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hright.symm
  refine ⟨pullback.lift F b' he, ?_⟩
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullback.lift_fst] using hF
  · rw [Category.assoc, pullback.lift_snd]
    apply (simplicialUndercategoryHomEquiv v D).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hb


/-! ### The interval of the enlarged diagram -/

open LeanFormalizations.Quasicategories
  (simplicialJoinColor isPullback_simplicialJoinInl_color
   simplicialJoinAssociator simplicialJoinInl_comp_associator simplicialJoinMapInr_comp_associator)

local instance : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "I" => (Δ[1] : SSet)
local notation "P" => (Δ[0] : SSet)
local notation "endpoint" => (fun i : Fin 2 ↦ (SSet.const (stdSimplex.obj₀Equiv.symm i) : P ⟶ I))

def cocartesianIntervalBase {A X : SSet.{u}} (b : A ⟶ X) :
    (cocartesianIntervalCorrespondence b).total ⟶ X :=
  opFunctor.map (CartesianIntervalCorrespondence.sourceCoordinate (opFunctor.map b)) ≫
    (opFunctorCompOpFunctorIso.app X).hom

@[reassoc (attr := simp)]
theorem cocartesianInterval_source_base {A X : SSet.{u}} (b : A ⟶ X) :
    (cocartesianIntervalCorrespondence b).sourceInclusion ≫ cocartesianIntervalBase b = b := by
  rw [cocartesianIntervalCorrespondence_sourceInclusion, cocartesianIntervalBase, Category.assoc,
    ← Functor.map_comp_assoc, CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate]
  change opFunctorCompOpFunctorIso.inv.app A ≫
      (opFunctor ⋙ opFunctor).map b ≫ opFunctorCompOpFunctorIso.hom.app X = _
  rw [← opFunctorCompOpFunctorIso.inv.naturality_assoc]
  simp

@[reassoc (attr := simp)]
theorem cocartesianInterval_target_base {A X : SSet.{u}} (b : A ⟶ X) :
    (cocartesianIntervalCorrespondence b).targetInclusion ≫ cocartesianIntervalBase b = 𝟙 X := by
  rw [cocartesianIntervalCorrespondence_targetInclusion, cocartesianIntervalBase, Category.assoc,
    ← Functor.map_comp_assoc, CartesianIntervalCorrespondence.sourceInclusion_sourceCoordinate]
  simp

private theorem intervalEndpoint_over {A X : SSet.{u}} (M : IntervalCorrespondence A X) :
    M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∧
    M.targetInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  constructor <;> rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

open CartesianIntervalCorrespondence in
private def oppositeZeroColorIso {L T : SSet.{u}} {c : T ⟶ I} {i : L ⟶ T}
    (h : IsPullback i (stdSimplex.isTerminalObj₀.from L) c (endpoint 0)) :
    L.op ≅ (colored (Over.mk (oppositeIntervalProjection c)) : SSet.{u}) :=
  opFunctor.mapIso h.isoPullback ≪≫ oppositeCorrespondenceFiberIso c 0 ≪≫
    (coloredFiberIso (oppositeIntervalProjection c)).symm

open CartesianIntervalCorrespondence in
@[reassoc]
private theorem oppositeZeroColorIso_hom_ι {L T : SSet.{u}} {c : T ⟶ I} {i : L ⟶ T}
    (h : IsPullback i (stdSimplex.isTerminalObj₀.from L) c (endpoint 0)) :
    (oppositeZeroColorIso h).hom ≫ (colored (Over.mk (oppositeIntervalProjection c))).ι =
      opFunctor.map i := by
  simp only [oppositeZeroColorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← coloredFiberIso_hom_fst (oppositeIntervalProjection c), Iso.inv_hom_id_assoc,
    show (oppositeCorrespondenceFiberIso c 0).hom ≫
        pullback.fst (oppositeIntervalProjection c) (endpoint 1) =
        opFunctor.map (pullback.fst c (endpoint 0)) from oppositeCorrespondenceFiberIso_hom_fst c 0,
    ← Functor.map_comp, h.isoPullback_hom_fst]

private theorem oppositeIntervalProjection_involutive {T : SSet.{u}} (c : T ⟶ I) :
    oppositeIntervalProjection (oppositeIntervalProjection c) =
      (opFunctorCompOpFunctorIso.app T).hom ≫ c := by
  rw [oppositeIntervalProjection, oppositeIntervalProjection, Functor.map_comp, Category.assoc]
  have h : opFunctor.map (stdSimplex.opIso.{u} ⦋1⦌).hom ≫ (stdSimplex.opIso ⦋1⦌).hom =
      (opFunctorCompOpFunctorIso.app I).hom := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    change stdSimplex.objEquiv.{u}.symm (SimplexCategory.rev.map (stdSimplex.objEquiv.{u}
      (stdSimplex.objEquiv.{u}.symm (SimplexCategory.rev.map (stdSimplex.objEquiv.{u} x))))) = x
    rw [Equiv.apply_symm_apply, SimplexCategory.rev_map_rev_map]
    exact Equiv.symm_apply_apply _ _
  rw [h]
  exact opFunctorCompOpFunctorIso.hom.naturality c



private def unopProbe {T N : SSet.{u}} : (T ⟶ N.op) ≃ (T.op ⟶ N) where
  toFun m := opFunctor.map m ≫ (opFunctorCompOpFunctorIso.app N).hom
  invFun a := opFunctor.preimage (a ≫ (opFunctorCompOpFunctorIso.app N).inv)
  left_inv m := by
    apply opFunctor.map_injective
    rw [Functor.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv a := by
    change opFunctor.map (opFunctor.preimage _) ≫ _ = a
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem unopProbe_precomp {T L N : SSet.{u}} (i : L ⟶ T) (m : T ⟶ N.op) :
    unopProbe (i ≫ m) = opFunctor.map i ≫ unopProbe m := by
  simp only [unopProbe, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]

private theorem unopProbe_coord {T X N : SSet.{u}} (m : T ⟶ N.op) (r : N ⟶ X.op) :
    opFunctor.map (m ≫ opFunctor.map r ≫ (opFunctorCompOpFunctorIso.app X).hom) =
      unopProbe m ≫ r := by
  simp only [unopProbe, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]
  have hn := opFunctorCompOpFunctorIso.hom.naturality r
  change opFunctor.map (opFunctor.map r) ≫ (opFunctorCompOpFunctorIso.app X.op).hom =
    (opFunctorCompOpFunctorIso.app N).hom ≫ r at hn
  exact congrArg (opFunctor.map m ≫ ·) hn

private theorem unopProbe_interval {T N : SSet.{u}} (p : N ⟶ I) (m : T ⟶ N.op) (c : T ⟶ I) :
    unopProbe m ≫ p = oppositeIntervalProjection c ↔ m ≫ oppositeIntervalProjection p = c := by
  have hh : oppositeIntervalProjection (m ≫ oppositeIntervalProjection p) = unopProbe m ≫ p := by
    rw [oppositeIntervalProjection, Functor.map_comp, Category.assoc,
      ← oppositeIntervalProjection, oppositeIntervalProjection_involutive]
    rfl
  rw [← hh]
  refine ⟨fun w ↦ ?_, congrArg oppositeIntervalProjection⟩
  have h := congrArg oppositeIntervalProjection w
  rw [oppositeIntervalProjection_involutive, oppositeIntervalProjection_involutive] at h
  exact (cancel_epi (opFunctorCompOpFunctorIso.app T).hom).1 h

private theorem unopProbe_intervalSource {A X L : SSet.{u}} (b : A ⟶ X) (l : L ⟶ A) :
    unopProbe (l ≫ (cocartesianIntervalCorrespondence b).sourceInclusion) =
      opFunctor.map l ≫ (CartesianIntervalCorrespondence.correspondence
        (opFunctor.map b)).targetInclusion := by
  rw [unopProbe_precomp, cocartesianIntervalCorrespondence_sourceInclusion]
  let N := CartesianIntervalCorrespondence.correspondence (opFunctor.map b)
  let t := N.targetInclusion
  change opFunctor.map l ≫ (opFunctor.map ((opFunctorCompOpFunctorIso.app A).inv ≫
    opFunctor.map t) ≫ (opFunctorCompOpFunctorIso.app N.total).hom) = opFunctor.map l ≫ t
  rw [Functor.map_comp, Category.assoc]
  have hn : opFunctor.map (opFunctor.map t) ≫ (opFunctorCompOpFunctorIso.app N.total).hom =
      (opFunctorCompOpFunctorIso.app A.op).hom ≫ t := opFunctorCompOpFunctorIso.hom.naturality t
  rw [hn]
  change opFunctor.map l ≫ ((opFunctorCompOpFunctorIso.app A.op).inv ≫
    (opFunctorCompOpFunctorIso.app A.op).hom ≫ t) = _
  rw [Iso.inv_hom_id_assoc]

open CartesianIntervalCorrespondence in
set_option maxHeartbeats 600000 in
/-- The strict interval represents the base map and its compatible label on the
zero fiber of the given interval probe. -/
theorem existsUnique_cocartesianInterval_probe {A X L T : SSet.{u}} (b : A ⟶ X)
    {c : T ⟶ I} {i : L ⟶ T}
    (h : IsPullback i (stdSimplex.isTerminalObj₀.from L) c (endpoint 0))
    (l : L ⟶ A) (g : T ⟶ X) (w : i ≫ g = l ≫ b) :
    ∃! m : T ⟶ (cocartesianIntervalCorrespondence b).total,
      m ≫ (cocartesianIntervalCorrespondence b).projection = c ∧
      m ≫ cocartesianIntervalBase b = g ∧
      i ≫ m = l ≫ (cocartesianIntervalCorrespondence b).sourceInclusion := by
  let b' := opFunctor.map b
  let C := Over.mk (oppositeIntervalProjection c)
  let E := oppositeZeroColorIso h
  let Q := constantProbe L.op 1
  have hi : opFunctor.map i ≫ C.hom = Q.hom := by
    change opFunctor.map i ≫ opFunctor.map c ≫ (stdSimplex.opIso ⦋1⦌).hom = _
    rw [← Functor.map_comp_assoc, h.w, show endpoint 0 = stdSimplex.δ (1 : Fin 2) from stdSimplex.δ_one_eq_const.symm,
      stdSimplex.δ_one_eq_const, SSet.comp_const,
      LeanFormalizations.Quasicategories.op_const, SSet.const_comp]
    rfl
  let j : Q ⟶ C := Over.homMk (opFunctor.map i) hi
  have hj : coloredMap j = (colored Q).ι ≫ E.hom := by
    apply (cancel_mono (colored C).ι).1
    rw [Category.assoc, oppositeZeroColorIso_hom_ι, coloredMap_ι]
    rfl
  let d : Probe b' C := ⟨opFunctor.map g, E.inv ≫ opFunctor.map l, by
    rw [← cancel_epi E.hom, oppositeZeroColorIso_hom_ι_assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp, ← Functor.map_comp, w]⟩
  let s : Q ⟶ totalOver b' :=
    constantProbeMap (opFunctor.map l) 1 ≫ targetOver b'
  have hs : (probeEquiv b' Q s).label = (colored Q).ι ≫ opFunctor.map l := by
    dsimp only [s]
    rw [probeEquiv_precomp_label, probeEquiv_targetOver]
    change coloredMap (constantProbeMap (opFunctor.map l) 1) ≫
      ((colored (constantProbe A.op 1)).ι ≫ 𝟙 A.op) = _
    rw [← Category.assoc, coloredMap_ι]
    change ((colored Q).ι ≫ opFunctor.map l) ≫ 𝟙 A.op = _
    rw [Category.comp_id]
  have hs' : s.left = unopProbe (l ≫ (cocartesianIntervalCorrespondence b).sourceInclusion) :=
    (unopProbe_intervalSource b l).symm
  have restrict (a : C ⟶ totalOver b') :
      j ≫ a = s ↔ (probeEquiv b' C a).label = d.label := by
    have ha := probeEquiv_precomp_label b' j a
    rw [hj, Category.assoc] at ha
    let : IsIso (colored Q).ι := colored_ι_isIso (colored_one L.op)
    constructor
    · intro eq
      rw [eq, hs] at ha
      apply (cancel_epi E.hom).1
      change E.hom ≫ _ = E.hom ≫ E.inv ≫ opFunctor.map l
      rw [Iso.hom_inv_id_assoc]
      exact ((cancel_epi (colored Q).ι).1 ha).symm
    · intro eq
      have heq : (probeEquiv b' Q (j ≫ a)).label = (probeEquiv b' Q s).label := by
        rw [ha, eq, hs]
        change (colored Q).ι ≫ E.hom ≫ E.inv ≫ opFunctor.map l = _
        rw [Iso.hom_inv_id_assoc]
      apply probeEquiv_ext b' _ heq
      exact (cancel_epi (colored Q).ι).1
        ((probeEquiv b' _ _).comm.trans
          ((congrArg (· ≫ b') heq).trans (probeEquiv b' _ s).comm.symm))
  let a := (probeEquiv b' C).symm d
  let m : T ⟶ (cocartesianIntervalCorrespondence b).total := unopProbe.symm a.left
  have hm : unopProbe m = a.left := Equiv.apply_symm_apply _ _
  have hmOver : m ≫ (cocartesianIntervalCorrespondence b).projection = c :=
    (unopProbe_interval (totalOver b').hom m c).1
      ((congrArg (· ≫ (totalOver b').hom) hm).trans (Over.w a))
  refine ⟨m, ⟨hmOver, ?_, ?_⟩, ?_⟩
  · apply opFunctor.map_injective
    change opFunctor.map (m ≫ opFunctor.map (sourceCoordinate b') ≫ _) = _
    rw [unopProbe_coord, hm, ← probeEquiv_base_eq_comp_sourceCoordinate,
      Equiv.apply_symm_apply]
  · apply unopProbe.injective
    rw [unopProbe_precomp, hm, ← hs']
    exact congrArg Over.Hom.left ((restrict a).2 (by simp only [a, Equiv.apply_symm_apply]))
  · intro m' ⟨hm'₁, hm'₂, hm'₃⟩
    let a' : C ⟶ totalOver b' := Over.homMk (unopProbe m') ((unopProbe_interval _ _ _).2 hm'₁)
    have hbase : (probeEquiv b' C a').base = d.base := by
      rw [probeEquiv_base_eq_comp_sourceCoordinate]
      exact (unopProbe_coord m' (sourceCoordinate b')).symm.trans (congrArg (opFunctor.map) hm'₂)
    have hlabel : (probeEquiv b' C a').label = d.label := by
      apply (restrict a').1
      apply Over.OverMorphism.ext
      change opFunctor.map i ≫ unopProbe m' = s.left
      rw [← unopProbe_precomp, hm'₃, hs']
    have hh : a' = a := probeEquiv_ext b'
      (hbase.trans (congrArg Probe.base (Equiv.apply_symm_apply (probeEquiv b' C) d)).symm)
      (hlabel.trans (congrArg Probe.label (Equiv.apply_symm_apply (probeEquiv b' C) d)).symm)
    exact unopProbe.injective ((congrArg Over.Hom.left hh).trans hm.symm)

private theorem cocartesianInterval_target_lift {A X T : SSet.{u}} (b : A ⟶ X)
    (m : T ⟶ (cocartesianIntervalCorrespondence b).total)
    (hm : m ≫ (cocartesianIntervalCorrespondence b).projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    m = (m ≫ cocartesianIntervalBase b) ≫ (cocartesianIntervalCorrespondence b).targetInclusion := by
  let M := cocartesianIntervalCorrespondence b
  let a : T ⟶ correspondenceFiber M.projection 1 :=
    pullback.lift m (stdSimplex.isTerminalObj₀.from T) (by rw [hm, SSet.comp_const])
  let l := a ≫ inv M.target
  have hl : l ≫ M.targetInclusion = m := by
    change a ≫ inv M.target ≫ M.target ≫ pullback.fst _ _ = _
    rw [IsIso.inv_hom_id_assoc, pullback.lift_fst]
  rw [← hl, Category.assoc, Category.assoc]
  change l ≫ M.targetInclusion = l ≫ (cocartesianIntervalCorrespondence b).targetInclusion ≫
    cocartesianIntervalBase b ≫ (cocartesianIntervalCorrespondence b).targetInclusion
  have h := cocartesianInterval_target_base b
  calc
    l ≫ M.targetInclusion = l ≫ (𝟙 X) ≫ M.targetInclusion := by rw [Category.id_comp]
    _ = _ := (congrArg (fun k ↦ l ≫ k ≫ M.targetInclusion) h.symm).trans
      (congrArg (l ≫ ·) (Category.assoc _ _ _))

@[reassoc]
private theorem linkProbe_inl {A X T : SSet.{u}} {a : A ⟶ X} {d : P ⟶ X}
    (r : T ⟶ relativeLink a d) :
    simplicialJoinInl T P ≫ (simplicialJoinBifunctor.map (r ×ₘ 𝟙 P) ≫ linkEvaluation a d) =
      r ≫ linkProjection a d ≫ a := by
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl]

@[reassoc]
private theorem linkProbe_inr {A X T : SSet.{u}} {a : A ⟶ X} {d : P ⟶ X}
    (r : T ⟶ relativeLink a d) :
    simplicialJoinInr T P ≫ (simplicialJoinBifunctor.map (r ×ₘ 𝟙 P) ≫ linkEvaluation a d) = d := by
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]

private theorem cocartesianInterval_link_color {A X T : SSet.{u}} (b : A ⟶ X)
    (d : P ⟶ X) (r : T ⟶ relativeLink (cocartesianIntervalCorrespondence b).sourceInclusion
      (d ≫ (cocartesianIntervalCorrespondence b).targetInclusion)) :
    simplicialJoinBifunctor.map (r ×ₘ 𝟙 P) ≫ linkEvaluation _ _ ≫
      (cocartesianIntervalCorrespondence b).projection = simplicialJoinColor T P := by
  let M := cocartesianIntervalCorrespondence b
  apply IntervalCorrespondence.intoInterval_eq_joinColor
  · rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Category.assoc (simplicialJoinInl T P),
      linkProbe_inl]
    rw [Category.assoc, Category.assoc, (intervalEndpoint_over M).1, SSet.comp_const, SSet.comp_const]
  · rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Category.assoc (simplicialJoinInr T P),
      linkProbe_inr]
    rw [Category.assoc, (intervalEndpoint_over M).2, SSet.comp_const]

private theorem relativeLink_probe_ext {A X T : SSet.{u}} {a : A ⟶ X} {d : P ⟶ X}
    {r s : T ⟶ relativeLink a d}
    (hl : r ≫ linkProjection a d = s ≫ linkProjection a d)
    (he : simplicialJoinBifunctor.map (r ×ₘ 𝟙 P) ≫ linkEvaluation a d =
      simplicialJoinBifunctor.map (s ×ₘ 𝟙 P) ≫ linkEvaluation a d) : r = s := by
  refine pullback.hom_ext ?_ hl
  apply (simplicialOvercategoryHomEquiv d T).injective
  exact Subtype.ext ((linkEvaluation_on_probe a d r).symm.trans
    (he.trans (linkEvaluation_on_probe a d s)))

private def relativeLink_probe {A X T : SSet.{u}} {a : A ⟶ X} {d : P ⟶ X}
    (l : T ⟶ A) (g : simplicialJoin T P ⟶ X)
    (h₀ : simplicialJoinInl T P ≫ g = l ≫ a) (h₁ : simplicialJoinInr T P ≫ g = d) :
    T ⟶ relativeLink a d :=
  pullback.lift ((simplicialOvercategoryHomEquiv d T).symm ⟨g, h₁⟩) l (by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact h₀)

@[reassoc (attr := simp)]
private theorem relativeLink_probe_projection {A X T : SSet.{u}} {a : A ⟶ X} {d : P ⟶ X}
    (l : T ⟶ A) (g : simplicialJoin T P ⟶ X) (h₀) (h₁) :
    relativeLink_probe (a := a) (d := d) l g h₀ h₁ ≫ linkProjection a d = l :=
  pullback.lift_snd _ _ _

private theorem relativeLink_probe_evaluation {A X T : SSet.{u}} {a : A ⟶ X} {d : P ⟶ X}
    (l : T ⟶ A) (g : simplicialJoin T P ⟶ X) (h₀) (h₁) :
    simplicialJoinBifunctor.map (relativeLink_probe (a := a) (d := d) l g h₀ h₁ ×ₘ 𝟙 P) ≫
      linkEvaluation a d = g := by
  rw [linkEvaluation_on_probe, relativeLink_probe, pullback.lift_fst, Equiv.apply_symm_apply]

private abbrev intervalLink {A X : SSet.{u}} (b : A ⟶ X) (d : P ⟶ X) :=
  relativeLink (cocartesianIntervalCorrespondence b).sourceInclusion
    (d ≫ (cocartesianIntervalCorrespondence b).targetInclusion)

private def cocartesianIntervalLinkMap {A X : SSet.{u}} (b : A ⟶ X) (d : P ⟶ X) :
    intervalLink b d ⟶ relativeLink b d :=
  relativeLink_probe (linkProjection _ _) (linkEvaluation _ _ ≫ cocartesianIntervalBase b)
    (by
      rw [linkEvaluation_inl_assoc]
      exact congrArg (linkProjection _ _ ≫ ·) (cocartesianInterval_source_base b))
    (by
      rw [linkEvaluation_inr_assoc, Category.assoc]
      exact (congrArg (d ≫ ·) (cocartesianInterval_target_base b)).trans (Category.comp_id d))

@[reassoc (attr := simp)]
private theorem cocartesianIntervalLinkMap_projection {A X : SSet.{u}} (b : A ⟶ X) (d : P ⟶ X) :
    cocartesianIntervalLinkMap b d ≫ linkProjection b d = linkProjection _ _ :=
  relativeLink_probe_projection _ _ _ _

private theorem cocartesianIntervalLinkMap_evaluation {A X : SSet.{u}} (b : A ⟶ X) (d : P ⟶ X) :
    simplicialJoinBifunctor.map (cocartesianIntervalLinkMap b d ×ₘ 𝟙 P) ≫ linkEvaluation b d =
      linkEvaluation _ _ ≫ cocartesianIntervalBase b :=
  relativeLink_probe_evaluation _ _ _ _

private theorem cocartesianIntervalLinkMap_probe_evaluation {A X T : SSet.{u}}
    (b : A ⟶ X) (d : P ⟶ X) (r : T ⟶ intervalLink b d) :
    simplicialJoinBifunctor.map ((r ≫ cocartesianIntervalLinkMap b d) ×ₘ 𝟙 P) ≫
      linkEvaluation b d =
      simplicialJoinBifunctor.map (r ×ₘ 𝟙 P) ≫ linkEvaluation _ _ ≫ cocartesianIntervalBase b := by
  have h : (r ×ₘ 𝟙 P) ≫ (cocartesianIntervalLinkMap b d ×ₘ 𝟙 P) =
      ((r ≫ cocartesianIntervalLinkMap b d) ×ₘ 𝟙 P) := by
    apply Prod.ext
    · rfl
    · exact Category.id_comp _
  rw [← h, Functor.map_comp, Category.assoc, cocartesianIntervalLinkMap_evaluation]

set_option maxHeartbeats 600000 in
private theorem isIso_cocartesianIntervalLinkMap {A X : SSet.{u}} (b : A ⟶ X) (d : P ⟶ X) :
    IsIso (cocartesianIntervalLinkMap b d) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let M := cocartesianIntervalCorrespondence b
  let G := cocartesianIntervalBase b
  have pb : IsPullback (simplicialJoinInl T P) (stdSimplex.isTerminalObj₀.from T)
      (simplicialJoinColor T P) (endpoint 0) := by
    rw [show endpoint 0 = stdSimplex.δ (1 : Fin 2) from stdSimplex.δ_one_eq_const.symm]
    exact isPullback_simplicialJoinInl_color T P
  constructor
  · intro r s hrs
    have hl : r ≫ linkProjection M.sourceInclusion (d ≫ M.targetInclusion) =
        s ≫ linkProjection M.sourceInclusion (d ≫ M.targetInclusion) := by
      simpa only [Category.assoc, cocartesianIntervalLinkMap_projection] using
        congrArg (· ≫ linkProjection b d) hrs
    have he := congrArg (fun z ↦ simplicialJoinBifunctor.map (z ×ₘ 𝟙 P) ≫ linkEvaluation b d) hrs
    rw [cocartesianIntervalLinkMap_probe_evaluation, cocartesianIntervalLinkMap_probe_evaluation] at he
    apply relativeLink_probe_ext hl
    let n (z : T ⟶ intervalLink b d) :=
      simplicialJoinBifunctor.map (z ×ₘ 𝟙 P) ≫ linkEvaluation M.sourceInclusion (d ≫ M.targetInclusion)
    let l := s ≫ linkProjection M.sourceInclusion (d ≫ M.targetInclusion)
    have hs : simplicialJoinInl T P ≫ n s = l ≫ M.sourceInclusion :=
      (linkProbe_inl s).trans (Category.assoc _ _ _).symm
    obtain ⟨a, _, hu⟩ := existsUnique_cocartesianInterval_probe b pb l (n s ≫ G) (by
      rw [← Category.assoc, hs, Category.assoc, cocartesianInterval_source_base])
    have hr : simplicialJoinInl T P ≫ n r = l ≫ M.sourceInclusion := by
      dsimp only [n, l]
      rw [linkProbe_inl, ← Category.assoc, hl]
    exact (hu (n r) ⟨by simpa only [n, Category.assoc] using cocartesianInterval_link_color b d r,
      (Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm), hr⟩).trans
      (hu (n s) ⟨by simpa only [n, Category.assoc] using cocartesianInterval_link_color b d s,
        rfl, hs⟩).symm
  · intro r
    let g := simplicialJoinBifunctor.map (r ×ₘ 𝟙 P) ≫ linkEvaluation b d
    let l := r ≫ linkProjection b d
    obtain ⟨m, ⟨hc, hg, hl⟩, _⟩ := existsUnique_cocartesianInterval_probe b pb l g
      ((linkProbe_inl r).trans (Category.assoc _ _ _).symm)
    have hright : simplicialJoinInr T P ≫ m = d ≫ M.targetInclusion := by
      have hw : (simplicialJoinInr T P ≫ m) ≫ M.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        rw [Category.assoc, hc]
        change LeanFormalizations.Quasicategories.simplicialJoinInr T P ≫ simplicialJoinColor T P = _
        rw [LeanFormalizations.Quasicategories.simplicialJoinInr_color,
          stdSimplex.δ_zero_eq_const, SSet.comp_const]
      refine (cocartesianInterval_target_lift b _ hw).trans ?_
      rw [Category.assoc (simplicialJoinInr T P), hg]
      exact congrArg (· ≫ M.targetInclusion) (linkProbe_inr r)
    let s : T ⟶ intervalLink b d := relativeLink_probe l m hl hright
    refine ⟨s, relativeLink_probe_ext ?_ ?_⟩
    · simp [s, l]
    · rw [cocartesianIntervalLinkMap_probe_evaluation, ← Category.assoc,
        relativeLink_probe_evaluation]
      exact hg

/-- The strict mixed comma object of the actual interval is the enlargement link
over the original base vertex. -/
def cocartesianIntervalLinkIso {A X : SSet.{u}} (b : A ⟶ X) (d : P ⟶ X) :
    relativeLink (cocartesianIntervalCorrespondence b).sourceInclusion
      (d ≫ (cocartesianIntervalCorrespondence b).targetInclusion) ≅ relativeLink b d :=
  haveI := isIso_cocartesianIntervalLinkMap b d
  asIso (cocartesianIntervalLinkMap b d)

@[reassoc (attr := simp)]
theorem cocartesianIntervalLinkIso_hom_projection {A X : SSet.{u}} (b : A ⟶ X) (d : P ⟶ X) :
    (cocartesianIntervalLinkIso b d).hom ≫ linkProjection b d = linkProjection _ _ :=
  cocartesianIntervalLinkMap_projection b d

theorem cocartesianIntervalLinkIso_evaluation {A X : SSet.{u}} (b : A ⟶ X) (d : P ⟶ X) :
    simplicialJoinBifunctor.map ((cocartesianIntervalLinkIso b d).hom ×ₘ 𝟙 P) ≫ linkEvaluation b d =
      linkEvaluation _ _ ≫ cocartesianIntervalBase b :=
  cocartesianIntervalLinkMap_evaluation b d

private def relativeLinkSourceIso {A A' X : SSet.{u}} {a : A ⟶ X} {a' : A' ⟶ X}
    (j : A ⟶ A') [IsIso j] (hj : j ≫ a' = a) (v : P ⟶ X) :
    relativeLink a v ≅ relativeLink a' v where
  hom := pullback.lift (pullback.fst _ _) (linkProjection _ _ ≫ j) (by
    rw [Category.assoc, hj, pullback.condition])
  inv := pullback.lift (pullback.fst _ _) (linkProjection _ _ ≫ inv j) (by
    rw [Category.assoc, ← hj, IsIso.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

set_option maxHeartbeats 600000 in
/-- The outside comma object used by the pointwise extension theorem is the
strict enlargement link. Its whole evaluation cone is over the original base. -/
theorem exists_cocartesianIntervalOutsideCommaIso {A X : SSet.{u}} (b : A ⟶ X)
    (x : OutsideVertex (LeftKanExtension.zeroVertices (cocartesianIntervalCorrespondence b).projection)) :
    let M := cocartesianIntervalCorrespondence b
    let Q := LeftKanExtension.zeroVertices M.projection
    let v := SSet.yonedaEquiv.symm x.val
    let G := cocartesianIntervalBase b
    ∃ e : relativeLink b (v ≫ G) ≅ commaLink Q x.val,
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 P) ≫ inducedCommaCone Q G x.val =
        linkEvaluation b (v ≫ G) ∧
      e.hom ≫ linkProjection (fullSubcategory M.total Q).ι v =
        linkProjection b (v ≫ G) ≫ M.source ≫
          (LeftKanExtension.zeroFiberIsoFullSubcategory M.projection).hom := by
  let M := cocartesianIntervalCorrespondence b
  let Q := LeftKanExtension.zeroVertices M.projection
  let v := SSet.yonedaEquiv.symm x.val
  let G := cocartesianIntervalBase b
  let d := v ≫ G
  have hx : v ≫ M.projection = endpoint 1 := by
    have hne : stdSimplex.obj₀Equiv (M.projection.app (op ⦋0⦌) x.val) ≠ 0 := by
      intro h
      apply x.property
      have hzero : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
        SimplexCategory.Hom.ext_zero_left _ _ rfl
      have hv : vertexAt x.val 0 = SSet.HomotopyCategory.mk x.val := by simp [vertexAt, hzero]
      rw [hv]
      change M.projection.app (op ⦋0⦌) x.val = stdSimplex.obj₀Equiv.symm 0
      exact stdSimplex.obj₀Equiv.eq_symm_apply.mpr h
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact stdSimplex.obj₀Equiv.eq_symm_apply.mpr (Fin.eq_one_of_ne_zero _ hne)
  have hd : v = d ≫ M.targetInclusion :=
    cocartesianInterval_target_lift b v hx
  let j := M.source ≫ (LeftKanExtension.zeroFiberIsoFullSubcategory M.projection).hom
  let _ : IsIso j := by dsimp only [j, M]; infer_instance
  have hj : j ≫ (fullSubcategory M.total Q).ι = M.sourceInclusion := by
    rw [Category.assoc, LeftKanExtension.zeroFiberIsoFullSubcategory_hom_ι]
  have compare (v' : P ⟶ M.total) (hv' : v' = d ≫ M.targetInclusion) :
      ∃ e₀ : intervalLink b d ≅ relativeLink (fullSubcategory M.total Q).ι v',
        e₀.hom ≫ linkProjection _ _ = linkProjection M.sourceInclusion (d ≫ M.targetInclusion) ≫ j ∧
        simplicialJoinBifunctor.map (e₀.hom ×ₘ 𝟙 P) ≫ linkEvaluation _ _ =
          linkEvaluation M.sourceInclusion (d ≫ M.targetInclusion) := by
    subst v'
    let e₀ := relativeLinkSourceIso j hj (d ≫ M.targetInclusion)
    refine ⟨e₀, pullback.lift_snd _ _ _, ?_⟩
    rw [linkEvaluation_on_probe, show e₀.hom ≫ pullback.fst _ _ = pullback.fst _ _
      from pullback.lift_fst _ _ _]
    rw [linkEvaluation]
  obtain ⟨e₀, hproj, hev⟩ := compare v hd
  let e := (cocartesianIntervalLinkIso b d).symm ≪≫ e₀
  have he₀ : simplicialJoinBifunctor.map (e₀.hom ×ₘ 𝟙 P) ≫ inducedCommaCone Q G x.val =
      linkEvaluation M.sourceInclusion (d ≫ M.targetInclusion) ≫ G := by
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) hev)
  refine ⟨e, ?_, ?_⟩
  · let B := cocartesianIntervalLinkIso b d
    have h : (B.inv ×ₘ 𝟙 P) ≫ (e₀.hom ×ₘ 𝟙 P) =
        ((B.inv ≫ e₀.hom) ×ₘ 𝟙 P) := Prod.ext rfl (Category.id_comp _)
    change simplicialJoinBifunctor.map ((B.inv ≫ e₀.hom) ×ₘ 𝟙 P) ≫ inducedCommaCone Q G x.val = _
    rw [← h, Functor.map_comp, Category.assoc, he₀, ← cocartesianIntervalLinkIso_evaluation,
      ← Category.assoc, ← Functor.map_comp]
    have h' : (B.inv ×ₘ 𝟙 P) ≫ (B.hom ×ₘ 𝟙 P) = 𝟙 _ :=
      Prod.ext B.inv_hom_id (Category.id_comp _)
    rw [h']
    exact (congrArg (· ≫ linkEvaluation b d) (CategoryTheory.Functor.map_id simplicialJoinBifunctor _)).trans
      (Category.id_comp _)
  · change ((cocartesianIntervalLinkIso b d).inv ≫ e₀.hom) ≫ linkProjection _ _ = _
    rw [Category.assoc, hproj, ← cocartesianIntervalLinkIso_hom_projection b d,
      Category.assoc (cocartesianIntervalLinkIso b d).hom, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 600000 in
/-- Lift a probe of the interval construction over a quasicategory base.
Its zero fiber is the prescribed small source of the lifting problem. -/
theorem exists_lift_of_small_interval_zeroFiber {Y X L T : SSet.{u}} [X.Quasicategory]
    {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hcolim : AdmitsSmallFilteredFiberColimits q κ τ)
    (htrans : PreservesSmallFilteredFiberColimits q κ τ)
    (hX : IsKappaSmall X τ) (hL : IsKappaSmall L τ)
    {c : T ⟶ I} {i : L ⟶ T}
    (pb : IsPullback i (stdSimplex.isTerminalObj₀.from L) c (endpoint 0))
    {f : L ⟶ Y} {g : T ⟶ X} (sq : CommSq f i q g) : sq.HasLift := by
  let A := Subcomplex.range f
  have hA : IsKappaSmall A.toSSet τ := hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange f) hL
  obtain ⟨B, hAB, _, hBq, hlinks⟩ :=
    exists_small_subcomplex_with_filtered_relativeLinks hq hκ hτ hκτ hsharp hfib hX A hA
  let : B.toSSet.Quasicategory := hBq
  let b := B.ι ≫ q
  let M := cocartesianIntervalCorrespondence b
  let G := cocartesianIntervalBase b
  have hB : ∀ d : P ⟶ X, IsKappaSmall (relativeLink b d) τ ∧ IsKappaFiltered (relativeLink b d) κ := by
    intro d
    have hd : SSet.const (SSet.yonedaEquiv d) = d := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [← hd]
    exact hlinks _
  obtain ⟨F, hF, hFq⟩ := exists_filtered_interval_lift b hq hcolim htrans G B.ι
    (cocartesianInterval_source_base b).symm (fun x ↦ by
      obtain ⟨e, _, _⟩ := exists_cocartesianIntervalOutsideCommaIso b x
      let d := SSet.yonedaEquiv.symm x.val ≫ G
      exact ⟨(hB d).1.of_mono e.inv, (isKappaFiltered_iff_of_iso e κ).1 (hB d).2⟩)
  let l := Subcomplex.toRange f ≫ Subcomplex.homOfLE hAB
  have hl : l ≫ B.ι = f := by
    rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  obtain ⟨m, ⟨_, hmg, hmi⟩, _⟩ := existsUnique_cocartesianInterval_probe b pb l g
    (by rw [← Category.assoc, hl, sq.w])
  refine CommSq.HasLift.mk' ⟨m ≫ F, ?_, ?_⟩
  · rw [← Category.assoc, hmi, Category.assoc, hF, hl]
  · rw [Category.assoc, hFq, hmg]

private theorem isKappaSmall_tensor_of_regular {A B : SSet.{u}} {τ : Cardinal.{u}}
    [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ) (hA : IsKappaSmall A τ) (hB : IsKappaSmall B τ) :
    IsKappaSmall (A ⊗ B) τ := by
  have hdeg (n : ℕ) : HasCardinalLT ((A ⊗ B) _⦋n⦌) τ :=
    hasCardinalLT_prod hτ.le (hasCardinalLT_degree hτ.le hA n) (hasCardinalLT_degree hτ.le hB n)
  have hNat : HasCardinalLT ℕ τ := by simpa [HasCardinalLT] using hτ
  refine (hasCardinalLT_sigma _ τ hNat hdeg).of_injective
    (fun z : (A ⊗ B).N ↦ ⟨z.dim, z.simplex⟩) ?_
  intro a b h
  obtain ⟨n, a, rfl⟩ := a.mk_surjective
  obtain ⟨m, b, rfl⟩ := b.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : (A ⊗ B).nonDegenerate n ↦ SSet.N.mk z.val z.property)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

private abbrev coneColor (D : SSet.{u}) : simplicialRightCone D ⟶ I :=
  simplicialJoinColor D P

private theorem coneZeroPullback (D : SSet.{u}) :
    IsPullback (simplicialRightConeDiagram.app D) (stdSimplex.isTerminalObj₀.from D)
      (coneColor D) (endpoint 0) := by
  rw [show endpoint 0 = stdSimplex.δ (1 : Fin 2) from stdSimplex.δ_one_eq_const.symm]
  exact isPullback_simplicialJoinInl_color D P

private theorem productConeZeroPullback (X D : SSet.{u}) :
    IsPullback (X ◁ simplicialRightConeDiagram.app D)
      (stdSimplex.isTerminalObj₀.from (X ⊗ D)) (snd X _ ≫ coneColor D) (endpoint 0) := by
  have p : IsPullback (X ◁ simplicialRightConeDiagram.app D) (snd X D) (snd X _)
      (simplicialRightConeDiagram.app D) := by
    refine IsPullback.of_isLimit' ⟨whiskerLeft_snd _ _⟩
      (PullbackCone.IsLimit.mk _ (fun s ↦ lift (s.fst ≫ fst X _) s.snd) ?_ ?_ ?_)
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, s.condition]
    · intro s
      exact lift_snd _ _
    · intro s l h₁ h₂
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        rw [← h₁, Category.assoc, whiskerLeft_fst]
      · exact h₂.trans (lift_snd _ _).symm
  have h := p.paste_vert (coneZeroPullback D)
  have he : snd X D ≫ stdSimplex.isTerminalObj₀.from D =
      stdSimplex.isTerminalObj₀.from (X ⊗ D) := stdSimplex.isTerminalObj₀.hom_ext _ _
  rwa [he] at h

private theorem intervalSource_isPullback {A X : SSet.{u}} (b : A ⟶ X) :
    IsPullback (cocartesianIntervalCorrespondence b).sourceInclusion (stdSimplex.isTerminalObj₀.from A)
      (cocartesianIntervalCorrespondence b).projection (endpoint 0) := by
  let M := cocartesianIntervalCorrespondence b
  refine (IsPullback.of_hasPullback M.projection (endpoint 0)).of_iso
    (asIso M.source).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change pullback.fst M.projection (endpoint 0) ≫ 𝟙 M.total =
      inv M.source ≫ M.sourceInclusion
    rw [Category.comp_id, IsIso.inv_hom_id_assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The enlarged interval extends every small subcomplex over a quasicategory
base on its actual source inclusion. -/
theorem exists_filtered_interval_extension {Y X : SSet.{u}} [X.Quasicategory]
    {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hcolim : AdmitsSmallFilteredFiberColimits q κ τ)
    (htrans : PreservesSmallFilteredFiberColimits q κ τ)
    (hX : IsKappaSmall X τ) (A : Y.Subcomplex) (hA : IsKappaSmall A.toSSet τ) :
    ∃ F : (cocartesianIntervalCorrespondence (A.ι ≫ q)).total ⟶ Y,
      (cocartesianIntervalCorrespondence (A.ι ≫ q)).sourceInclusion ≫ F = A.ι ∧
      F ≫ q = cocartesianIntervalBase (A.ι ≫ q) := by
  let b := A.ι ≫ q
  have sq : CommSq A.ι (cocartesianIntervalCorrespondence b).sourceInclusion q
      (cocartesianIntervalBase b) := ⟨(cocartesianInterval_source_base b).symm⟩
  obtain ⟨l⟩ := (exists_lift_of_small_interval_zeroFiber hq hκ hτ hκτ hsharp hfib hcolim htrans
    hX hA (intervalSource_isPullback b) sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

private theorem isKappaFiltered_sections_of_interval_extensions {Y X : SSet.{u}} {q : Y ⟶ X}
    (hq : IsCocartesianFibration q) {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hω : Cardinal.aleph0 < τ) (hX : IsKappaSmall X τ)
    (h : ∀ (A : Y.Subcomplex), IsKappaSmall A.toSSet τ →
      ∃ F : (cocartesianIntervalCorrespondence (A.ι ≫ q)).total ⟶ Y,
        (cocartesianIntervalCorrespondence (A.ι ≫ q)).sourceInclusion ≫ F = A.ι ∧
        F ≫ q = cocartesianIntervalBase (A.ι ≫ q)) :
    IsKappaFiltered (sectionSpace q (𝟙 X)) τ := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  apply isKappaFiltered_sections_of_product_cone_lifts hq hτ
  intro D hD f hf
  let A := Subcomplex.range f
  let l : X ⊗ D ⟶ A.toSSet := Subcomplex.toRange f
  let M := cocartesianIntervalCorrespondence (A.ι ≫ q)
  have hl : l ≫ A.ι = f := Subcomplex.toRange_ι _
  obtain ⟨F, hF, hFq⟩ := h A
    (hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange f) (isKappaSmall_tensor_of_regular hω hX hD))
  obtain ⟨m, ⟨_, hmG, hml⟩, _⟩ := existsUnique_cocartesianInterval_probe (A.ι ≫ q)
    (productConeZeroPullback X D) l (fst X _) (by
      rw [whiskerLeft_fst, ← Category.assoc, hl, hf]
      rfl)
  exact ⟨m ≫ F, by rw [← Category.assoc, hml, Category.assoc, hF, hl],
    by rw [Category.assoc, hFq, hmG]⟩

set_option maxHeartbeats 900000 in
private theorem isCofinal_evaluation_of_interval_extensions {Y X : SSet.{u}} {q : Y ⟶ X}
    (hq : IsCocartesianFibration q) {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hω : Cardinal.aleph0 < τ) (hX : IsKappaSmall X τ)
    (h : ∀ (A : Y.Subcomplex), IsKappaSmall A.toSSet τ →
      ∃ F : (cocartesianIntervalCorrespondence (A.ι ≫ q)).total ⟶ Y,
        (cocartesianIntervalCorrespondence (A.ι ≫ q)).sourceInclusion ≫ F = A.ι ∧
        F ≫ q = cocartesianIntervalBase (A.ι ≫ q))
    (x : X _⦋0⦌) : IsCofinal (strictFiberSectionEvaluation q x) := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  apply isCofinal_strictFiberSectionEvaluation_of_cone_lifts hq x
  dsimp only
  intro y D hD f a hy ha
  let E := pullback q (SSet.const x : P ⟶ X)
  let D' := simplicialRightCone D
  let K := simplicialJoin P D
  let K' := simplicialRightCone K
  let i := simplicialRightConeDiagram.app D
  let j := simplicialRightConeDiagram.app K
  let fr := (sectionSpaceHomEquiv q (𝟙 X) D f).val
  let ar : K ⟶ Y := a ≫ pullback.fst q (SSet.const x)
  have hfr : fr ≫ q = fst X D := (sectionSpaceHomEquiv q (𝟙 X) D f).property.trans (Category.comp_id _)
  have har : ar ≫ q = SSet.const x := by
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  let A₀ := Subcomplex.range fr
  let A₁ := Subcomplex.range ar
  let A := A₀ ⊔ A₁
  have hsmallD : IsKappaSmall D τ :=
    hasCardinalLT_of_finite _ _ hτ.aleph0_le
  have hsmallP : IsKappaSmall P τ :=
    hasCardinalLT_of_finite _ _ hτ.aleph0_le
  have h₀ : IsKappaSmall A₀.toSSet τ := hasCardinalLT_nonDegenerate_of_epi
    (Subcomplex.toRange fr) (isKappaSmall_tensor_of_regular hω hX hsmallD)
  have h₁ : IsKappaSmall A₁.toSSet τ := hasCardinalLT_nonDegenerate_of_epi
    (Subcomplex.toRange ar) (IsKappaSmall.join hτ.aleph0_le hsmallP hsmallD)
  let stages : Bool → Y.Subcomplex := fun b ↦ cond b A₀ A₁
  have hstages : (⨆ b, stages b) = A := by simp [stages, iSup_bool_eq, A]
  have hA : IsKappaSmall A.toSSet τ := by
    rw [← hstages]
    exact IsKappaSmall.iSup stages (hasCardinalLT_of_finite _ _ hτ.aleph0_le)
      (by intro b; cases b; exacts [h₁, h₀])
  let l₀ : X ⊗ D ⟶ A.toSSet := Subcomplex.toRange fr ≫ Subcomplex.homOfLE le_sup_left
  let l₁ : K ⟶ A.toSSet := Subcomplex.toRange ar ≫ Subcomplex.homOfLE le_sup_right
  have hl₀ : l₀ ≫ A.ι = fr := by rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  have hl₁ : l₁ ≫ A.ι = ar := by rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  let b := A.ι ≫ q
  let M := cocartesianIntervalCorrespondence b
  let G := cocartesianIntervalBase b
  obtain ⟨F, hF, hFq⟩ := h A hA
  obtain ⟨m₀, ⟨hc₀, hg₀, hm₀⟩, _⟩ := existsUnique_cocartesianInterval_probe b
    (productConeZeroPullback X D) l₀ (fst X D') (by
      rw [whiskerLeft_fst]
      exact hfr.symm.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hl₀).symm))
  obtain ⟨m₁, ⟨hc₁, hg₁, hm₁⟩, _⟩ := existsUnique_cocartesianInterval_probe b
    (coneZeroPullback K) l₁ (SSet.const x : K' ⟶ X) (by
      rw [SSet.comp_const, ← Category.assoc, hl₁, har])
  let z (S : SSet.{u}) : S ⟶ X ⊗ S := lift (SSet.const x) (𝟙 S)
  let w := simplicialJoinBifunctor.map (simplicialJoinInr P D ×ₘ 𝟙 P)
  have hlabel : z D ≫ l₀ = simplicialJoinInr P D ≫ l₁ := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hl₀, Category.assoc, hl₁]
    exact (comp_strictFiberSectionEvaluation_fst q x f).symm.trans
      ((congrArg (· ≫ pullback.fst q (SSet.const x)) ha).symm.trans (Category.assoc _ _ _))
  have agree : z D' ≫ m₀ = w ≫ m₁ := by
    obtain ⟨m, _, hu⟩ := existsUnique_cocartesianInterval_probe b (coneZeroPullback D)
      (z D ≫ l₀) (SSet.const x : D' ⟶ X) (by
        rw [SSet.comp_const, Category.assoc, ← Category.assoc l₀, hl₀, hfr, lift_fst])
    have hz : i ≫ z D' = z D ≫ (X ◁ i) := by
      apply CartesianMonoidalCategory.hom_ext
      · change (i ≫ z D') ≫ fst X D' = _ ≫ fst X D'
        rw [Category.assoc, Category.assoc, whiskerLeft_fst]
        change i ≫ lift (SSet.const x) (𝟙 D') ≫ fst X D' = lift (SSet.const x) (𝟙 D) ≫ fst X D
        rw [lift_fst, lift_fst, SSet.comp_const]
      · change (i ≫ z D') ≫ snd X D' = _ ≫ snd X D'
        rw [Category.assoc, Category.assoc, whiskerLeft_snd]
        change i ≫ lift (SSet.const x) (𝟙 D') ≫ snd X D' =
          lift (SSet.const x) (𝟙 D) ≫ snd X D ≫ i
        rw [lift_snd, lift_snd_assoc, Category.comp_id, Category.id_comp]
    have hw : i ≫ w = simplicialJoinInr P D ≫ j := by
      exact simplicialJoinInl_naturality (simplicialJoinInr P D) (𝟙 P)
    apply (hu (z D' ≫ m₀) ⟨?_, ?_, ?_⟩).trans (hu (w ≫ m₁) ⟨?_, ?_, ?_⟩).symm
    · rw [Category.assoc, hc₀, lift_snd_assoc, Category.id_comp]
    · rw [Category.assoc, hg₀, lift_fst]
    · rw [← Category.assoc, hz, Category.assoc, hm₀, ← Category.assoc]
    · rw [Category.assoc, hc₁]
      exact LeanFormalizations.Quasicategories.simplicialJoinColor_naturality _ _
    · rw [Category.assoc, hg₁, SSet.comp_const]
    · rw [← Category.assoc, hw, Category.assoc, hm₁, ← Category.assoc, ← hlabel]
  let F₀ := m₀ ≫ F
  have hF₀ : F₀ ≫ q = fst X D' := by rw [Category.assoc, hFq, hg₀]
  let e := sectionSpaceHomEquiv q (𝟙 X) D'
  let F' := e.symm ⟨F₀, hF₀.trans (Category.comp_id _).symm⟩
  have hF' : (e F').val = F₀ := congrArg Subtype.val (e.apply_symm_apply _)
  let J := simplicialJoinAssociator P D P
  let v := J.inv ≫ m₁ ≫ F
  have hv : v ≫ q = SSet.const x := by
    rw [Category.assoc, Category.assoc, hFq, hg₁, SSet.comp_const]
  let B : simplicialJoin P D' ⟶ E := pullback.lift v (stdSimplex.isTerminalObj₀.from _)
    (by rw [hv, SSet.comp_const])
  have hBfst : B ≫ pullback.fst _ _ = v := pullback.lift_fst _ _ _
  have hb : simplicialJoinBifunctor.map (𝟙 P ×ₘ i) ≫ B = a := by
    apply pullback.hom_ext
    · rw [Category.assoc, hBfst]
      have hJ : simplicialJoinBifunctor.map (𝟙 P ×ₘ i) ≫ J.inv = j := by
        apply (cancel_mono J.hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (simplicialJoinInl_comp_associator P D P).symm
      change simplicialJoinBifunctor.map (𝟙 P ×ₘ i) ≫ J.inv ≫ m₁ ≫ F = ar
      rw [← Category.assoc, hJ, ← Category.assoc, hm₁, Category.assoc, hF, hl₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨F', B, ?_, hb, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv q (𝟙 X) D).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    change (X ◁ i) ≫ (e F').val = fr
    rw [hF', ← Category.assoc, hm₀, Category.assoc, hF, hl₀]
  · rw [← hy, ← hb, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, hBfst, Category.assoc F', comp_strictFiberSectionEvaluation_fst q x F']
      change simplicialJoinInr P D' ≫ v = z D' ≫ (e F').val
      rw [hF']
      have hJ : simplicialJoinInr P D' ≫ J.inv = w := by
        apply (cancel_mono J.hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (simplicialJoinMapInr_comp_associator P D P).symm
      change simplicialJoinInr P D' ≫ J.inv ≫ m₁ ≫ F = z D' ≫ m₀ ≫ F
      rw [← Category.assoc, hJ, ← Category.assoc, ← agree, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Both conclusions of HTT 5.4.4.2 over a quasicategory base, on the
original section simplicial set and strict evaluation maps. -/
theorem filtered_sections_and_cofinal_evaluation_of_quasicategory {Y X : SSet.{u}} [X.Quasicategory]
    {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hcolim : AdmitsSmallFilteredFiberColimits q κ τ)
    (htrans : PreservesSmallFilteredFiberColimits q κ τ)
    (hX : IsKappaSmall X τ) :
    IsKappaFiltered (sectionSpace q (𝟙 X)) τ ∧
      ∀ x : X _⦋0⦌, IsCofinal (strictFiberSectionEvaluation q x) := by
  have h := exists_filtered_interval_extension hq hκ hτ hκτ hsharp hfib hcolim htrans hX
  exact ⟨isKappaFiltered_sections_of_interval_extensions hq hτ (hκ.aleph0_le.trans_lt hκτ) hX h,
    isCofinal_evaluation_of_interval_extensions hq hτ (hκ.aleph0_le.trans_lt hκτ) hX h⟩

end

/-! ### Vertex fibers of the base replacement -/

open LeanFormalizations.Quasicategories (oppositeVertexFiberIso oppositeVertexFiberIso_hom_fst)

section

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitDiagram_of_categoricalEquivalences {D C E : SSet.{u}}
    [C.Quasicategory] [E.Quasicategory] {f : C ⟶ E} (hf : categoricalEquivalences f)
    (h : ∀ a : D ⟶ C, ∃ c : simplicialRightCone D ⟶ C,
      simplicialRightConeDiagram.app D ≫ c = a ∧ IsColimitDiagram c) (a : D ⟶ E) :
    ∃ c : simplicialRightCone D ⟶ E,
      simplicialRightConeDiagram.app D ≫ c = a ∧ IsColimitDiagram c := by
  obtain ⟨W, hW, _, r, t, _, _, hr, ht⟩ := hf.exists_brownFactorization
  let : W.Quasicategory := hW
  have sa : CommSq (Subcomplex.isInitialBot.to W) (⊥ : D.Subcomplex).ι t a :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨l⟩ := ((ht _ inferInstance).sq_hasLift sa).exists_lift
  obtain ⟨c, hc, hcol⟩ := h (l.l ≫ r)
  let : Mono (simplicialRightConeDiagram.app D) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion D
  have sr : CommSq l.l (simplicialRightConeDiagram.app D) r c := ⟨hc.symm⟩
  obtain ⟨m⟩ := ((hr _ (monomorphisms.infer_property _)).sq_hasLift sr).exists_lift
  have hmr : IsColimitDiagram (m.l ≫ r) := m.fac_right.symm ▸ hcol
  have hcm := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms hr) m.l).1 hmr
  exact ⟨m.l ≫ t, by rw [← Category.assoc, m.fac_left, l.fac_right],
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms ht) m.l).2 hcm⟩

/-- The map from the original base to the opposite of its chosen replacement. -/
abbrev filteredSectionsReplacementBase {X B : SSet.{u}} (j : X.op ⟶ B) : X ⟶ B.op :=
  (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map j



set_option backward.isDefEq.respectTransparency false in
private theorem replacementBase_vertices_surjective {X B : SSet.{u}} {j : X.op ⟶ B}
    (hj : innerAnodyneExtensions j) :
    Function.Surjective ((filteredSectionsReplacementBase j).app (op ⦋0⦌)) := by
  intro z
  obtain ⟨x, hx⟩ := (SSet.innerAnodyneExtensions.bijective_app_zero hj).2
    (opObjEquiv z)
  refine ⟨opObjEquiv x, opObjEquiv.injective ?_⟩
  exact hx

set_option backward.isDefEq.respectTransparency false in
private theorem replacementBase_vertex_equation {X B : SSet.{u}} (j : X.op ⟶ B) (x : X _⦋0⦌) :
    opObjEquiv.symm (j.app (op ⦋0⦌) (opObjEquiv.symm x)) =
      (filteredSectionsReplacementBase j).app (op ⦋0⦌) x := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_baseChangeFiber_to_extension
    {Q Z S B : SSet.{u}} {q : Q ⟶ S} {p : Z ⟶ B} (j : S ⟶ B)
    (a : Q ⟶ pullback p j) (w : a ≫ pullback.snd p j = q)
    (x : (Δ[0] : SSet.{u}) ⟶ S)
    (h : SimplicialMap.IsCategoricalEquivalence (baseChangeMap w x)) :
    ∃ m : pullback q x ⟶ pullback p (x ≫ j), categoricalEquivalences m ∧
      m ≫ pullback.fst p (x ≫ j) = pullback.fst q x ≫ a ≫ pullback.fst p j := by
  let e := pullbackLeftPullbackSndIso p j x
  refine ⟨baseChangeMap w x ≫ e.hom,
    categoricalEquivalences.comp_mem _ _ h.categoricalEquivalences (categoricalEquivalences.of_isIso _),
    ?_⟩
  rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, baseChangeMap_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Strict vertex fibers of the original coCartesian fibration and of the
opposite of its marked extension are categorically equivalent, by maps with
the actual first projection to the extended total space. -/
theorem exists_categoricalEquivalences_replacementFiber
    {Y X Z B : SSet.{u}} {q : Y ⟶ X} {p : Z ⟶ B} (j : X.op ⟶ B)
    (a : Y.op ⟶ pullback p j) (w : a ≫ pullback.snd p j = opFunctor.map q)
    (h : ∀ x : (Δ[0] : SSet.{u}) ⟶ X.op,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w x))
    (x : X _⦋0⦌) :
    let x' := (filteredSectionsReplacementBase j).app (op ⦋0⦌) x
    ∃ m : pullback q (SSet.const x : Δ[0] ⟶ X) ⟶
        pullback (opFunctor.map p) (SSet.const x' : Δ[0] ⟶ B.op),
      categoricalEquivalences m ∧
      m ≫ pullback.fst (opFunctor.map p) (SSet.const x') =
        pullback.fst q (SSet.const x) ≫ (opFunctorCompOpFunctorIso.app Y).inv ≫
          opFunctor.map (a ≫ pullback.fst p j) := by
  let s : (Δ[0] : SSet.{u}) ⟶ X.op := SSet.const (opObjEquiv.symm x)
  let y := j.app (op ⦋0⦌) (opObjEquiv.symm x)
  have hs : s ≫ j = SSet.const y := SSet.const_comp _ _
  obtain ⟨m, hm, hfst⟩ := categoricalEquivalences_baseChangeFiber_to_extension j a w s (h s)
  let e := oppositeVertexFiberIso q x
  let E := (opFunctorCompOpFunctorIso.app (pullback q (SSet.const x : Δ[0] ⟶ X))).symm ≪≫
    opFunctor.mapIso e
  let k := pullback.congrHom (f₁ := p) rfl hs
  have hk : k.hom ≫ pullback.fst p (SSet.const y) = pullback.fst p (s ≫ j) := by
    exact pullback.lift_fst _ _ _
  let F := opFunctor.mapIso k ≪≫ oppositeVertexFiberIso p y
  have hy : opObjEquiv.symm y = (filteredSectionsReplacementBase j).app (op ⦋0⦌) x :=
    replacementBase_vertex_equation j x
  dsimp only
  rw [← hy]
  refine ⟨E.hom ≫ opFunctor.map m ≫ F.hom, ?_, ?_⟩
  · exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_op_iff m).2 hm)
        (categoricalEquivalences.of_isIso _))
  · change (E.hom ≫ opFunctor.map m ≫ F.hom) ≫ pullback.fst _ _ = _
    simp only [E, F, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [oppositeVertexFiberIso_hom_fst,
      ← Functor.map_comp opFunctor k.hom (pullback.fst p (SSet.const y)), hk,
      ← Functor.map_comp opFunctor m (pullback.fst p (s ≫ j)), hfst,
      ← Functor.map_comp opFunctor e.hom (pullback.fst (opFunctor.map q) s ≫ a ≫ pullback.fst p j),
      ← Category.assoc e.hom, oppositeVertexFiberIso_hom_fst, Functor.map_comp, ← Category.assoc]
    have hn := opFunctorCompOpFunctorIso.inv.naturality (pullback.fst q (SSet.const x : Δ[0] ⟶ X))
    change pullback.fst q (SSet.const x : Δ[0] ⟶ X) ≫ (opFunctorCompOpFunctorIso.app Y).inv =
       (opFunctorCompOpFunctorIso.app _).inv ≫ opFunctor.map (opFunctor.map (pullback.fst q (SSet.const x))) at hn
    rw [← hn, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isCocartesianFibration_op_of_isCartesianFibration {Z B : SSet.{u}} {p : Z ⟶ B}
    (hp : IsCartesianFibration p) : IsCocartesianFibration (opFunctor.map p) := by
  change IsCartesianFibration (opFunctor.map (opFunctor.map p))
  have e : opFunctor.map (opFunctor.map p) ≫ (opFunctorCompOpFunctorIso.app B).hom =
      (opFunctorCompOpFunctorIso.app Z).hom ≫ p := opFunctorCompOpFunctorIso.hom.naturality p
  have he := congrArg (· ≫ (opFunctorCompOpFunctorIso.app B).inv) e
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at he
  rw [he]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp hp (isCartesianFibration_of_isIso _))

set_option backward.isDefEq.respectTransparency false in
/-- Transfer the filteredness and colimit existence hypotheses to all strict
vertex fibers of the actual base replacement. -/
theorem replacement_filtered_fibers_and_colimits
    {Y X Z B : SSet.{u}} {q : Y ⟶ X} {p : Z ⟶ B} (j : X.op ⟶ B)
    (hj : innerAnodyneExtensions j) (hq : IsCocartesianFibration q)
    (hp : IsCartesianFibration p) (a : Y.op ⟶ pullback p j)
    (w : a ≫ pullback.snd p j = opFunctor.map q)
    (h : ∀ x : (Δ[0] : SSet.{u}) ⟶ X.op,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w x))
    {κ τ : Cardinal.{v}}
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hcolim : AdmitsSmallFilteredFiberColimits q κ τ) :
    (∀ x : B.op _⦋0⦌, IsKappaFiltered (pullback (opFunctor.map p)
      (SSet.const x : Δ[0] ⟶ B.op)) τ) ∧
      AdmitsSmallFilteredFiberColimits (opFunctor.map p) κ τ := by
  let p' := opFunctor.map p
  have hp' : IsCocartesianFibration p' := isCocartesianFibration_op_of_isCartesianFibration hp
  have fiber_q := ((isCocartesianFibration_iff_shared q).1 hq).1
  have fiber_p := ((isCocartesianFibration_iff_shared p').1 hp').1
  have hQ (s : (Δ[0] : SSet.{u}) ⟶ X) : (pullback q s).Quasicategory := by
    let : InnerFibration (pullback.snd q s) := (innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback q s) fiber_q)
    exact quasicategory_of_innerFibration (pullback.snd q s)
  have hP (s : (Δ[0] : SSet.{u}) ⟶ B.op) : (pullback p' s).Quasicategory := by
    let : InnerFibration (pullback.snd p' s) := (innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback p' s) fiber_p)
    exact quasicategory_of_innerFibration (pullback.snd p' s)
  have transfer (z : B.op _⦋0⦌) :
      ∃ (x : X _⦋0⦌) (m : pullback q (SSet.const x : Δ[0] ⟶ X) ⟶
        pullback p' (SSet.const z : Δ[0] ⟶ B.op)), categoricalEquivalences m := by
    obtain ⟨x, rfl⟩ := replacementBase_vertices_surjective hj z
    obtain ⟨m, hm, _⟩ := exists_categoricalEquivalences_replacementFiber j a w h x
    exact ⟨x, m, hm⟩
  refine ⟨fun z ↦ ?_, ?_⟩
  · obtain ⟨x, m, hm⟩ := transfer z
    let := hQ (SSet.const x)
    let := hP (SSet.const z)
    exact (isKappaFiltered_iff_of_categoricalEquivalence hm).1 (hfib x)
  · unfold AdmitsSmallFilteredFiberColimits
    intro D hD hDfil s
    -- Express the original map as its vertex representative before applying the fiber comparison.
    have hs : SSet.const (SSet.yonedaEquiv s) = s := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [← hs]
    intro c
    obtain ⟨x, m, hm⟩ := transfer (SSet.yonedaEquiv s)
    let := hQ (SSet.const x)
    let := hP (SSet.const (SSet.yonedaEquiv s))
    exact exists_colimitDiagram_of_categoricalEquivalences hm (hcolim hD hDfil _) c

end


/-! ### Applying the comparison to the original lifting problems -/

section

set_option backward.isDefEq.respectTransparency false

private theorem unopProbe_inverse_equation {T N : SSet.{u}} (r : T.op ⟶ N) :
    unopProbe ((opFunctorCompOpFunctorIso.app T).inv ≫ opFunctor.map r) = r := by
  change opFunctor.map ((opFunctorCompOpFunctorIso.app T).inv ≫ opFunctor.map r) ≫
    (opFunctorCompOpFunctorIso.app N).hom = r
  rw [Functor.map_comp, Category.assoc]
  have hn : opFunctor.map (opFunctor.map r) ≫ (opFunctorCompOpFunctorIso.app N).hom =
      (opFunctorCompOpFunctorIso.app T.op).hom ≫ r := opFunctorCompOpFunctorIso.hom.naturality r
  rw [hn]
  exact Iso.inv_hom_id_assoc (opFunctorCompOpFunctorIso.app T.op) r

private theorem unopProbe_postcomp {T N B : SSet.{u}} (m : T ⟶ N.op) (p : N ⟶ B) :
    unopProbe (m ≫ opFunctor.map p) = unopProbe m ≫ p := by
  change opFunctor.map (m ≫ opFunctor.map p) ≫ (opFunctorCompOpFunctorIso.app B).hom =
    (opFunctor.map m ≫ (opFunctorCompOpFunctorIso.app N).hom) ≫ p
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (opFunctor.map m ≫ ·) (opFunctorCompOpFunctorIso.hom.naturality p)

private theorem exists_original_filtered_interval_extension_of_based_extension
    {Y X Z B : SSet.{u}} [B.Quasicategory]
    {q : Y ⟶ X} (hq : IsCocartesianFibration q) {p : Z ⟶ B} (hp : IsCartesianFibration p)
    {j : X.op ⟶ B} (hj : innerAnodyneExtensions j)
    (a : Y.op ⟶ pullback p j) (w : a ≫ pullback.snd p j = opFunctor.map q)
    (hFib : ∀ x : (Δ[0] : SSet.{u}) ⟶ X.op,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w x))
    (hDescend : ∀ {U V : SSet.{u}} {i : U ⟶ V} [Mono i] {f : U ⟶ Y} {g : V ⟶ X}
        (sq : CommSq f i q g) (l : V.op ⟶ Z),
        opFunctor.map i ≫ l = opFunctor.map f ≫ a ≫ pullback.fst p j →
        l ≫ p = opFunctor.map g ≫ j → sq.HasLift)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hcolim : AdmitsSmallFilteredFiberColimits q κ τ)
    (htrans : PreservesSmallFilteredFiberColimits (opFunctor.map p) κ τ)
    (hB : IsKappaSmall B.op τ) (A : Y.Subcomplex) (hA : IsKappaSmall A.toSSet τ) :
    ∃ F : (cocartesianIntervalCorrespondence (A.ι ≫ q)).total ⟶ Y,
      (cocartesianIntervalCorrespondence (A.ι ≫ q)).sourceInclusion ≫ F = A.ι ∧
      F ≫ q = cocartesianIntervalBase (A.ι ≫ q) := by
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let p' := opFunctor.map p
  let v := (opFunctorCompOpFunctorIso.app Y).inv ≫ opFunctor.map (a ≫ pullback.fst p j)
  let k := filteredSectionsReplacementBase j
  have hv : v ≫ p' = q ≫ k := by
    change ((opFunctorCompOpFunctorIso.app Y).inv ≫ opFunctor.map (a ≫ pullback.fst p j)) ≫
        opFunctor.map p = q ≫ (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map j
    rw [Category.assoc, ← Functor.map_comp, Category.assoc, pullback.condition,
      ← Category.assoc, w, Functor.map_comp]
    exact (opFunctorCompOpFunctorIso.inv.naturality_assoc q (opFunctor.map j)).symm
  obtain ⟨hf', hc'⟩ := replacement_filtered_fibers_and_colimits j hj hq hp a w hFib hfib hcolim
  let b := A.ι ≫ q
  let M := cocartesianIntervalCorrespondence b
  let G := cocartesianIntervalBase b
  let i := M.sourceInclusion
  let : Mono i := (intervalSource_isPullback b).mono_fst_of_mono
    (stdSimplex.isTerminalObj₀.mono_from (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]))
  have sq : CommSq A.ι i q G := ⟨(cocartesianInterval_source_base b).symm⟩
  have sq' : CommSq (A.ι ≫ v) i p' (G ≫ k) := ⟨by
    rw [Category.assoc, hv, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨l⟩ := (exists_lift_of_small_interval_zeroFiber (isCocartesianFibration_op_of_isCartesianFibration hp)
    hκ hτ hκτ hsharp hf' hc' htrans hB hA (intervalSource_isPullback b) sq').exists_lift
  have hl : opFunctor.map i ≫ unopProbe l.l =
      opFunctor.map A.ι ≫ a ≫ pullback.fst p j := by
    rw [← unopProbe_precomp, l.fac_left, unopProbe_precomp]
    exact congrArg (opFunctor.map A.ι ≫ ·) (unopProbe_inverse_equation (a ≫ pullback.fst p j))
  have hl' : unopProbe l.l ≫ p = opFunctor.map G ≫ j := by
    rw [← unopProbe_postcomp, l.fac_right, unopProbe_precomp]
    exact congrArg (opFunctor.map G ≫ ·) (unopProbe_inverse_equation j)
  obtain ⟨r⟩ := (hDescend sq (unopProbe l.l) hl hl').exists_lift
  exact ⟨r.l, r.fac_left, r.fac_right⟩

/-- Both conclusions on the original simplicial base, given the transport
condition on the chosen based extension. The other fiber hypotheses descend
from the original fibration through the actual strict vertex-fiber maps. -/
theorem filtered_sections_and_cofinal_evaluation_of_based_extension
    {Y X Z B : SSet.{u}} [B.Quasicategory]
    {q : Y ⟶ X} (hq : IsCocartesianFibration q) {p : Z ⟶ B} (hp : IsCartesianFibration p)
    {j : X.op ⟶ B} (hj : innerAnodyneExtensions j)
    (a : Y.op ⟶ pullback p j) (w : a ≫ pullback.snd p j = opFunctor.map q)
    (hFib : ∀ x : (Δ[0] : SSet.{u}) ⟶ X.op,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w x))
    (hDescend : ∀ {U V : SSet.{u}} {i : U ⟶ V} [Mono i] {f : U ⟶ Y} {g : V ⟶ X}
        (sq : CommSq f i q g) (l : V.op ⟶ Z),
        opFunctor.map i ≫ l = opFunctor.map f ≫ a ≫ pullback.fst p j →
        l ≫ p = opFunctor.map g ≫ j → sq.HasLift)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hcolim : AdmitsSmallFilteredFiberColimits q κ τ)
    (htrans : PreservesSmallFilteredFiberColimits (opFunctor.map p) κ τ)
    (hX : IsKappaSmall X τ) (hB : IsKappaSmall B.op τ) :
    IsKappaFiltered (sectionSpace q (𝟙 X)) τ ∧
      ∀ x : X _⦋0⦌, IsCofinal (strictFiberSectionEvaluation q x) := by
  have h := exists_original_filtered_interval_extension_of_based_extension hq hp hj a w hFib
    hDescend hκ hτ hκτ hsharp hfib hcolim htrans hB
  exact ⟨isKappaFiltered_sections_of_interval_extensions hq hτ (hκ.aleph0_le.trans_lt hκτ) hX h,
    isCofinal_evaluation_of_interval_extensions hq hτ (hκ.aleph0_le.trans_lt hκτ) hX h⟩

end


/-! ### Edge predicates on the replacement base -/

section

set_option backward.isDefEq.respectTransparency false

private def compatibleEdgeSubcomplex {B : SSet.{u}} (P : ((Δ[1] : SSet.{u}) ⟶ B) → Prop) :
    B.Subcomplex where
  obj n := {s | ∀ a : (Δ[1] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    P (a ≫ SSet.yonedaEquiv.symm s)}
  map {n m} f s hs a := by
    change P (a ≫ SSet.yonedaEquiv.symm (B.map f.unop.op s))
    rw [← SSet.yonedaEquiv_symm_naturality_left, ← Category.assoc]
    exact hs _

private theorem compatibleEdge_of_map {B : SSet.{u}}
    {P : ((Δ[1] : SSet.{u}) ⟶ B) → Prop}
    (g : (Δ[1] : SSet.{u}) ⟶ compatibleEdgeSubcomplex P) :
    P (g ≫ (compatibleEdgeSubcomplex P).ι) := by
  have h := (SSet.yonedaEquiv g).property (𝟙 _)
  rwa [Category.id_comp, Subcomplex.yonedaEquiv_coe, Equiv.symm_apply_apply] at h

/-- An edge property closed under identities and composition in actual
triangles extends from the image of an inner-anodyne map to its entire target. -/
theorem edgeProperty_of_innerAnodyne {S B : SSet.{u}} {i : S ⟶ B}
    (hi : innerAnodyneExtensions i) (P : ((Δ[1] : SSet.{u}) ⟶ B) → Prop)
    (hId : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, P (stdSimplex.σ (0 : Fin 1) ≫ v))
    (hComp : ∀ t : (Δ[2] : SSet.{u}) ⟶ B,
      P (stdSimplex.δ (2 : Fin 3) ≫ t) → P (stdSimplex.δ (0 : Fin 3) ≫ t) →
      P (stdSimplex.δ (1 : Fin 3) ≫ t))
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ S, P (e ≫ i)) (e : (Δ[1] : SSet.{u}) ⟶ B) : P e := by
  let C := compatibleEdgeSubcomplex P
  have regular : innerFibrations C.ι := by
    intro U V g hg
    rcases hg with ⟨j, h₀, hₙ⟩
    rename_i n
    refine ⟨fun {a b} sq ↦ ?_⟩
    have memHorn {z : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2]}
        (hz : Subcomplex.range z ≤ horn (n + 2) j) : P (z ≫ b) := by
      rw [← Subcomplex.lift_ι z hz, Category.assoc, ← sq.w, ← Category.assoc]
      exact compatibleEdge_of_map _
    have edges (z : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2]) : P (z ≫ b) := by
      cases n with
      | zero =>
        have hj : j = (1 : Fin 3) := by
          have hh : ∀ a : Fin 3, a ≠ 0 → a ≠ Fin.last 2 → a = 1 := by decide
          exact hh j (ne_of_gt h₀) (ne_of_lt hₙ)
        subst j
        have face (k : Fin 3) (hk : k ≠ 1) : P (stdSimplex.δ k ≫ b) := by
          rw [← horn.ι_ι 1 k hk, Category.assoc, ← sq.w, ← Category.assoc]
          exact compatibleEdge_of_map _
        rcases stdSimplex_two_edge_cases z with hdeg | rfl | rfl | rfl
        · rw [stdSimplex_edge_eq_of_apply_eq z hdeg, Category.assoc]
          exact hId _
        · exact face 0 (by decide)
        · exact hComp b (face 2 (by decide)) (face 0 (by decide))
        · exact face 2 (by decide)
      | succ n =>
        apply memHorn
        rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
          horn_obj_eq_univ j 1 (by omega)]
        trivial
    have hr : Subcomplex.range b ≤ C := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      intro z
      rw [Equiv.symm_apply_apply]
      exact edges z
    refine CommSq.HasLift.mk' ⟨Subcomplex.lift b hr, ?_, Subcomplex.lift_ι _ _⟩
    apply (cancel_mono C.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, sq.w]
  have hr : Subcomplex.range i ≤ C := by
    rw [← Subcomplex.preimage_eq_top_iff, eq_top_iff]
    intro n x _ z
    rw [← SSet.yonedaEquiv_symm_comp x i, ← Category.assoc]
    exact h _
  have sq : CommSq (Subcomplex.lift i hr) i C.ι (𝟙 B) :=
    ⟨(Subcomplex.lift_ι _ _).trans (Category.comp_id _).symm⟩
  obtain ⟨l⟩ := ((hi _ regular).sq_hasLift sq).exists_lift
  have he := compatibleEdge_of_map (e ≫ l.l)
  change P ((e ≫ l.l) ≫ C.ι) at he
  rwa [Category.assoc, l.fac_right, Category.comp_id] at he

/-- The actual comparison from the original base to the opposite of the
replacement is inner anodyne. -/
theorem innerAnodyneExtensions_filteredSectionsReplacementBase
    {X B : SSet.{u}} {j : X.op ⟶ B} (hj : innerAnodyneExtensions j) :
    innerAnodyneExtensions (filteredSectionsReplacementBase j) :=
  innerAnodyneExtensions.comp_mem _ _
    (innerAnodyneExtensions.of_isIso _)
    (LeanFormalizations.Quasicategories.innerAnodyneExtensions_op hj)

end

/-! ### CoCartesian transport over the replacement -/

open LeanFormalizations.Quasicategories
  (sectionEdge_vertex mem_cocartesianEdgeSections_obj_zero edgeSectionEvaluation
   edgeSectionEvaluation_fst_eq_family)

noncomputable section
set_option backward.isDefEq.respectTransparency false
open RelativeColimitEdgeTransport IntervalCorrespondence
local notation "I" => (Δ[1] : SSet)

private abbrev Endpoint {X S : SSet.{u}} (p : X ⟶ S) (e : I ⟶ S) (i : Fin 2) :
    endpointFiber p e i ⟶ X := pullback.fst p (stdSimplex.δ i ≫ e)

private abbrev leftFace (K : SSet.{u}) (i : Fin 2) : K ⟶ I ⊗ K :=
  lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ i) (𝟙 K)

@[reassoc]
private theorem endpointIso_fst {X S : SSet.{u}} (p : X ⟶ S) (e : I ⟶ S) (i : Fin 2) :
    (edgeEndpointFiberIso p e i).hom ≫ Endpoint p e i =
      pullback.fst _ _ ≫ pullback.fst p e := by
  change (_ ≫ _) ≫ Endpoint p e i = _
  rw [Category.assoc]
  have hh : (pullback.congrHom (f₁ := p) rfl
      (congrArg (· ≫ e) (Category.comp_id (stdSimplex.δ i)))).hom ≫ Endpoint p e i =
      pullback.fst p ((stdSimplex.δ i ≫ 𝟙 I) ≫ e) := pullback.lift_fst _ _ _
  rw [hh, pullbackLeftPullbackSndIso_hom_fst]

private theorem exists_transport_of_leftCylinder {K X S : SSet.{u}} {p : X ⟶ S} {e : I ⟶ S}
    (a : K ⟶ endpointFiber p e 1) (F : I ⊗ K ⟶ X)
    (h₀ : leftFace K 1 ≫ F = a ≫ Endpoint p e 1)
    (hF : F ≫ p = fst I K ≫ e)
    (hCo : ∀ x : K _⦋0⦌, IsCocartesianEdge p (lift (𝟙 I) (SSet.const x) ≫ F)) :
    ∃ t : Transport p e a, t.diagram ≫ Endpoint p e 0 = leftFace K 0 ≫ F := by
  let H : I ⊗ K ⟶ pullback p e := pullback.lift F (fst I K) hF
  let q := pullback.snd p e
  let k := sectionSpaceHomEquiv q (𝟙 I) K
  let s := k.symm ⟨H, (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm⟩
  have hs : (k s).val = H := congrArg Subtype.val (k.apply_symm_apply _)
  have hr : Subcomplex.range s ≤ edgeSections p e := by
    rw [← Subcomplex.preimage_eq_top_iff, eq_top_iff]
    intro n x _ f
    rw [← NatTrans.naturality_apply, sectionEdge_vertex]
    change LeanFormalizations.Quasicategories.IsCocartesianEdge q
      (lift (𝟙 I) (SSet.const _) ≫ (k s).val)
    rw [hs]
    apply (isCocartesianEdge_iff_shared _ _).1
    apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p e)
    rw [Category.assoc, pullback.lift_fst]
    exact hCo _
  let r := (edgeSections p e).lift s hr
  have he (i : Fin 2) :
      r ≫ (edgeSections p e).ι ≫ edgeSectionEvaluation q (𝟙 I) i ≫
        (edgeEndpointFiberIso p e i).hom ≫ Endpoint p e i = leftFace K i ≫ F := by
    rw [endpointIso_fst, ← Category.assoc r, Subcomplex.lift_ι]
    rw [← Category.assoc (edgeSectionEvaluation q (𝟙 I) i), ← Category.assoc s,
      edgeSectionEvaluation_fst_eq_family]
    change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
      (stdSimplex.δ i ▷ K) ≫ (k s).val) ≫ pullback.fst p e = _
    rw [hs, Category.assoc, Category.assoc, pullback.lift_fst,
      ← Category.assoc (lift _ _), lift_whiskerRight]
    exact congrArg (fun g : K ⟶ Δ[0] ↦ lift (g ≫ stdSimplex.δ i) (𝟙 K) ≫ F)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hsource : r ≫ RelativeColimitEdgeTransport.source p e = a := by
    apply pullback.hom_ext
    · simpa only [RelativeColimitEdgeTransport.source, LeanFormalizations.Quasicategories.cocartesianEdgeSectionSource, Category.assoc]
        using (he 1).trans h₀
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let t : Transport p e a := ⟨r, hsource⟩
  refine ⟨t, ?_⟩
  exact (Category.assoc _ _ _).trans (he 0)

private theorem locallyCocartesian_of_cocartesian {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) : IsLocallyCocartesianFibration p := by
  have hshared := (isCocartesianFibration_iff_shared p).1 hp
  exact ⟨(innerFibration_iff p).2 hshared.1, fun e ↦
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback p e) hshared)⟩

private theorem preserves_of_colimit_transport {K X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsLocallyCocartesianFibration p) {e : I ⟶ S}
    (t : Transport p e (𝟙 _)) (h : ∀ c : simplicialRightCone K ⟶ endpointFiber p e 1,
      IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram))
    (c : simplicialRightCone K ⟶ endpointFiber p e 1) (hc : IsColimitDiagram c)
    (r : Transport p e c) : IsColimitDiagram r.diagram := by
  let t' : Transport p e c := (Category.comp_id c) ▸ t.precomp c
  have ht : t'.diagram = c ≫ t.diagram := by
    simp [t', Transport.diagram, Transport.precomp, Category.assoc]
  exact (t'.isColimitDiagram_iff hp r).1 (ht.symm ▸ h c hc)

private theorem leftFace_braiding (K : SSet.{u}) (i : Fin 2) :
    intervalFace K i.rev ≫ (β_ K I).hom = leftFace K i := by
  rw [intervalFace, lift_braiding_hom]
  congr 1
  have hh : stdSimplex.δ i = (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ I) := by
    simpa only [Fin.rev_rev] using stdSimplex_δ_rev i.rev
  exact ((congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) hh).trans (SSet.comp_const _ _)).symm

private theorem left_transport {K X S : SSet.{u}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (e : I ⟶ S) (a : K ⟶ endpointFiber p e 1) :
    ∃ (F : K ⊗ I ⟶ X) (t : Transport p e a),
      F ≫ p = snd K I ≫ e ∧
      intervalFace K 0 ≫ F = a ≫ Endpoint p e 1 ∧
      intervalFace K 1 ≫ F = t.diagram ≫ Endpoint p e 0 ∧
      ∀ x : K _⦋0⦌, IsCocartesianEdge p (intervalEdge x ≫ F) := by
  obtain ⟨H, h₀, hH, hHCo⟩ := MarkedSSet.exists_cocartesian_lift_leftCylinder hp
    (a ≫ Endpoint p e 1) (fst I K ≫ e) (by
      rw [Category.assoc, pullback.condition, lift_fst_assoc]
      rw [Category.assoc]
      exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2) ≫ e)
        (stdSimplex.isTerminalObj₀.hom_ext (a ≫ pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ e)) _))
  obtain ⟨t, ht⟩ := exists_transport_of_leftCylinder a H h₀ hH hHCo
  refine ⟨(β_ K I).hom ≫ H, t, ?_, ?_, ?_, fun x ↦ ?_⟩
  · rw [Category.assoc, hH, braiding_hom_fst_assoc]
  · rw [← Category.assoc, ← show (1 : Fin 2).rev = 0 by rfl, leftFace_braiding]
    exact h₀
  · rw [← Category.assoc, ← show (0 : Fin 2).rev = 1 by rfl, leftFace_braiding]
    exact ht.symm
  · rw [← Category.assoc, intervalEdge, lift_braiding_hom]
    exact hHCo x

/-- Colimit preservation along one actual base edge. -/
def PreservesSmallFilteredFiberColimitsOn {X S : SSet.{u}} (p : X ⟶ S)
    (κ τ : Cardinal.{v}) (e : I ⟶ S) : Prop :=
  ∃ t : Transport p e (𝟙 _), ∀ {D : SSet.{u}}, LeanFormalizations.Quasicategories.IsKappaSmall D τ →
    IsKappaFiltered D κ → ∀ c : simplicialRightCone D ⟶ endpointFiber p e 1,
      IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram)

private def edgeFiberIso {X S : SSet.{u}} (p : X ⟶ S) {e e' : I ⟶ S} {i i' : Fin 2}
    (h : stdSimplex.δ i ≫ e = stdSimplex.δ i' ≫ e') :
    endpointFiber p e i ≅ endpointFiber p e' i' :=
  pullback.congrHom rfl h

@[reassoc (attr := simp)]
private theorem edgeFiberIso_fst {X S : SSet.{u}} (p : X ⟶ S) {e e' : I ⟶ S}
    {i i' : Fin 2} (h : stdSimplex.δ i ≫ e = stdSimplex.δ i' ≫ e') :
    (edgeFiberIso p h).hom ≫ Endpoint p e' i' = Endpoint p e i := by
  exact pullback.lift_fst _ _ _

private theorem preserves_colimit_postcompose_fiberIso {K X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p]
    {e e' : I ⟶ S} {i i' : Fin 2} (w : stdSimplex.δ i ≫ e = stdSimplex.δ i' ≫ e')
    (c : simplicialRightCone K ⟶ endpointFiber p e i) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ (edgeFiberIso p w).hom) := by
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (endpointFiber p e i).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let : (endpointFiber p e' i').Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (edgeFiberIso p w).hom) c).2 hc

set_option maxHeartbeats 600000 in
theorem preservesSmallFilteredFiberColimitsOn_long {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCocartesianFibration p) {κ τ : Cardinal.{v}}
    (σ : (Δ[2] : SSet.{u}) ⟶ S)
    (h₂ : PreservesSmallFilteredFiberColimitsOn p κ τ (stdSimplex.δ 2 ≫ σ))
    (h₀ : PreservesSmallFilteredFiberColimitsOn p κ τ (stdSimplex.δ 0 ≫ σ)) :
    PreservesSmallFilteredFiberColimitsOn p κ τ (stdSimplex.δ 1 ≫ σ) := by
  let hloc := locallyCocartesian_of_cocartesian hp
  let : InnerFibration p := hloc.innerFibration
  let e₂ := stdSimplex.δ (2 : Fin 3) ≫ σ
  let e₀ := stdSimplex.δ (0 : Fin 3) ≫ σ
  let e₁ := stdSimplex.δ (1 : Fin 3) ≫ σ
  have mid : stdSimplex.δ (0 : Fin 2) ≫ e₂ = stdSimplex.δ (1 : Fin 2) ≫ e₀ := by
    simp only [e₂, e₀, ← Category.assoc]
    exact congrArg (· ≫ σ) (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide))
  have start : stdSimplex.δ (1 : Fin 2) ≫ e₁ = stdSimplex.δ (1 : Fin 2) ≫ e₂ := by
    simp only [e₁, e₂, ← Category.assoc]
    exact congrArg (· ≫ σ) (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1))
  have finish : stdSimplex.δ (0 : Fin 2) ≫ e₀ = stdSimplex.δ (0 : Fin 2) ≫ e₁ := by
    simp only [e₀, e₁, ← Category.assoc]
    exact congrArg (· ≫ σ) (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 0))
  obtain ⟨t⟩ := nonempty_transport hloc e₁ (𝟙 _)
  refine ⟨t, ?_⟩
  intro D hD hDf c hc
  let K := simplicialRightCone D
  let a := c ≫ (edgeFiberIso p start).hom
  obtain ⟨F, r₂, hFp, hF₀, hF₁, hFCo⟩ := left_transport hp e₂ a
  have ha := preserves_colimit_postcompose_fiberIso start c hc
  obtain ⟨t₂, ht₂⟩ := h₂
  have hcol₂ := preserves_of_colimit_transport hloc t₂ (ht₂ hD hDf) a ha r₂
  let b := r₂.diagram ≫ (edgeFiberIso p mid).hom
  obtain ⟨G, r₀, hGp, hG₀, hG₁, hGCo⟩ := left_transport hp e₀ b
  have hb := preserves_colimit_postcompose_fiberIso mid r₂.diagram hcol₂
  obtain ⟨t₀, ht₀⟩ := h₀
  have hcol₀ := preserves_of_colimit_transport hloc t₀ (ht₀ hD hDf) b hb r₀
  have hJoin : intervalFace K 1 ≫ F = intervalFace K 0 ≫ G := by
    rw [hF₁, hG₀]
    change _ = (r₂.diagram ≫ (edgeFiberIso p mid).hom) ≫ Endpoint p e₀ 1
    rw [Category.assoc, edgeFiberIso_fst]
  obtain ⟨H, hHp, hH₀, hH₁, hHCo⟩ :=
    exists_cocartesianCylinder_comp p σ F G hJoin hFp hGp hFCo hGCo
  let L := (β_ I K).hom ≫ H
  have hL₀ : leftFace K 1 ≫ L = c ≫ Endpoint p e₁ 1 := by
    rw [← leftFace_braiding]
    change intervalFace K 0 ≫ (β_ K I).hom ≫ (β_ I K).hom ≫ H = _
    rw [SymmetricCategory.symmetry_assoc, hH₀, hF₀]
    change (c ≫ (edgeFiberIso p start).hom) ≫ Endpoint p e₂ 1 = _
    rw [Category.assoc, edgeFiberIso_fst]
  have hLp : L ≫ p = fst I K ≫ e₁ := by
    rw [Category.assoc, hHp, braiding_hom_snd_assoc]
  have hLCo (x : K _⦋0⦌) : IsCocartesianEdge p (lift (𝟙 I) (SSet.const x) ≫ L) := by
    rw [← Category.assoc, lift_braiding_hom]
    exact hHCo x
  obtain ⟨r, hr⟩ := exists_transport_of_leftCylinder c L hL₀ hLp hLCo
  have hr' : r.diagram = r₀.diagram ≫ (edgeFiberIso p finish).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, edgeFiberIso_fst, hr, ← leftFace_braiding]
      change intervalFace K 1 ≫ (β_ K I).hom ≫ (β_ I K).hom ≫ H = _
      rw [SymmetricCategory.symmetry_assoc, hH₁, hG₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hlarge := preserves_colimit_postcompose_fiberIso finish r₀.diagram hcol₀
  let r' : Transport p e₁ c := (Category.comp_id c) ▸ t.precomp c
  have hr'' : r'.diagram = c ≫ t.diagram := by
    simp [r', Transport.diagram, Transport.precomp, Category.assoc]
  rw [← hr'']
  exact (r.isColimitDiagram_iff hloc r').1 (hr'.symm ▸ hlarge)

theorem preservesSmallFilteredFiberColimitsOn_degenerate {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCocartesianFibration p) (κ τ : Cardinal.{v}) (x : (Δ[0] : SSet.{u}) ⟶ S) :
    PreservesSmallFilteredFiberColimitsOn p κ τ (stdSimplex.σ 0 ≫ x) := by
  let : InnerFibration p := (locallyCocartesian_of_cocartesian hp).innerFibration
  let e : I ⟶ S := stdSimplex.σ 0 ≫ x
  let K := endpointFiber p e 1
  let F : I ⊗ K ⟶ X := snd I K ≫ Endpoint p e 1
  have hh : stdSimplex.δ (1 : Fin 2) ≫ e = x := by
    have he : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{u}) :=
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    rw [← Category.assoc, he, Category.id_comp]
  have hh' : stdSimplex.δ (0 : Fin 2) ≫ e = x := by
    have he : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{u}) :=
      CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
    rw [← Category.assoc, he, Category.id_comp]
  have hf : F ≫ p = fst I K ≫ e := by
    dsimp only [F, Endpoint]
    rw [Category.assoc, pullback.condition]
    have hl := congrArg ((snd I K ≫ pullback.snd p (stdSimplex.δ 1 ≫ e)) ≫ ·) hh
    exact (Category.assoc _ _ _).symm.trans (hl.trans
      ((congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.assoc _ _ _)))
  have h₀ : leftFace K 1 ≫ F = (𝟙 K) ≫ Endpoint p e 1 :=
    lift_snd_assoc _ _ _
  have hcc (y : K _⦋0⦌) : IsCocartesianEdge p (lift (𝟙 I) (SSet.const y) ≫ F) := by
    dsimp only [F]
    rw [lift_snd_assoc, SSet.const_comp]
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p _)
  obtain ⟨t, ht⟩ := exists_transport_of_leftCylinder (𝟙 K) F h₀ hf hcc
  have he := hh.trans hh'.symm
  have htid : t.diagram = (edgeFiberIso p he).hom := by
    apply pullback.hom_ext
    · rw [edgeFiberIso_fst, ht]
      exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨t, ?_⟩
  intro D _ _ c hc
  rw [htid]
  exact preserves_colimit_postcompose_fiberIso he c hc

/-- For the actual opposite base replacement, transport preservation
reduces to preservation on the images of original base edges. -/
theorem preservesSmallFilteredFiberColimits_of_replacement_edges
    {X Y B : SSet.{u}} [B.Quasicategory] {p : Y ⟶ B.op} (hp : IsCocartesianFibration p)
    {j : X.op ⟶ B} (hj : innerAnodyneExtensions j) {κ τ : Cardinal.{v}}
    (h : ∀ e : I ⟶ X,
      PreservesSmallFilteredFiberColimitsOn p κ τ (e ≫ filteredSectionsReplacementBase j)) :
    PreservesSmallFilteredFiberColimits p κ τ := by
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  intro e
  exact edgeProperty_of_innerAnodyne (innerAnodyneExtensions_filteredSectionsReplacementBase hj)
    (PreservesSmallFilteredFiberColimitsOn p κ τ) (preservesSmallFilteredFiberColimitsOn_degenerate hp κ τ)
    (preservesSmallFilteredFiberColimitsOn_long hp) h e

private def edgeFiberMap {A B X Y : SSet.{u}} {q : A ⟶ X} {p : B ⟶ Y}
    {f : A ⟶ B} {k : X ⟶ Y} (w : f ≫ p = q ≫ k) (e : I ⟶ X) (i : Fin 2) :
    endpointFiber q e i ⟶ endpointFiber p (e ≫ k) i :=
  pullback.lift (Endpoint q e i ≫ f) (pullback.snd q (stdSimplex.δ i ≫ e)) (by
    rw [Category.assoc, w, ← Category.assoc (Endpoint q e i), pullback.condition,
      Category.assoc, Category.assoc (stdSimplex.δ i)])

@[reassoc (attr := simp)]
private theorem edgeFiberMap_fst {A B X Y : SSet.{u}} {q : A ⟶ X} {p : B ⟶ Y}
    {f : A ⟶ B} {k : X ⟶ Y} (w : f ≫ p = q ≫ k) (e : I ⟶ X) (i : Fin 2) :
    edgeFiberMap w e i ≫ Endpoint p (e ≫ k) i = Endpoint q e i ≫ f :=
  pullback.lift_fst _ _ _

private theorem isColimit_of_equal_class {K B : SSet.{u}} [B.Quasicategory]
    {b c : simplicialRightCone K ⟶ B} (h : SSet.functionSpaceIsoClass b = SSet.functionSpaceIsoClass c)
    (hc : IsColimitDiagram c) : IsColimitDiagram b := by
  let f := stdSimplex.isTerminalObj₀.from B
  let : InnerFibration f := (quasicategory_iff_of_isTerminal f stdSimplex.isTerminalObj₀).1 inferInstance
  exact (isRelativeColimitDiagram_stdSimplexZero_iff _).1
    ((isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq f h).2
      ((isRelativeColimitDiagram_stdSimplexZero_iff _).2 hc))

set_option maxHeartbeats 700000 in
private theorem preserves_on_image_of_cocartesian_comparison
    {A B X Y : SSet.{u}} {q : A ⟶ X} {p : B ⟶ Y}
    (hq : IsCocartesianFibration q) (hp : IsCocartesianFibration p)
    {f : A ⟶ B} {k : X ⟶ Y} (w : f ≫ p = q ≫ k)
    (hf : ∀ a : I ⟶ A, IsCocartesianEdge q a → IsCocartesianEdge p (a ≫ f))
    {e : I ⟶ X} {κ τ : Cardinal.{v}} (h : PreservesSmallFilteredFiberColimitsOn q κ τ e)
    (he : ∀ i : Fin 2, categoricalEquivalences (edgeFiberMap w e i)) :
    PreservesSmallFilteredFiberColimitsOn p κ τ (e ≫ k) := by
  let hqLoc := locallyCocartesian_of_cocartesian hq
  let hpLoc := locallyCocartesian_of_cocartesian hp
  let : InnerFibration q := hqLoc.innerFibration
  let : InnerFibration p := hpLoc.innerFibration
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (endpointFiber q e 1).Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  let : (endpointFiber q e 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  let : (endpointFiber p (e ≫ k) 1).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let : (endpointFiber p (e ≫ k) 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let f₁ := edgeFiberMap w e 1
  let f₀ := edgeFiberMap w e 0
  obtain ⟨t'⟩ := nonempty_transport hpLoc (e ≫ k) (𝟙 _)
  refine ⟨t', ?_⟩
  intro D hD hDf c hc
  let K := simplicialRightCone D
  have hsurj := (SSet.categoricalEquivalences_iff_postcomposition f₁).1
    (he 1) K
  obtain ⟨z, hz⟩ := hsurj.surjective (SSet.functionSpaceIsoClass c)
  obtain ⟨b, rfl⟩ := SSet.functionSpaceIsoClass_surjective K
    (endpointFiber q e 1) z
  rw [SSet.post_functionSpaceIsoClass] at hz
  have hb : IsColimitDiagram b :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (he 1) b).1 (isColimit_of_equal_class hz hc)
  obtain ⟨F, r, hFp, hF₀, hF₁, hFCo⟩ := left_transport hq e b
  obtain ⟨t, ht⟩ := h
  have hr := preserves_of_colimit_transport hqLoc t (ht hD hDf) b hb r
  let H := (β_ I K).hom ≫ F ≫ f
  have hH₀ : leftFace K 1 ≫ H = (b ≫ f₁) ≫ Endpoint p (e ≫ k) 1 := by
    rw [← leftFace_braiding]
    change intervalFace K 0 ≫ (β_ K I).hom ≫ (β_ I K).hom ≫ F ≫ f = _
    rw [SymmetricCategory.symmetry_assoc, ← Category.assoc (intervalFace K 0), hF₀,
      Category.assoc, Category.assoc, edgeFiberMap_fst]
  have hHp : H ≫ p = fst I K ≫ (e ≫ k) := by
    rw [Category.assoc, Category.assoc, w, ← Category.assoc F, hFp, Category.assoc,
      braiding_hom_snd_assoc]
  have hHCo (x : K _⦋0⦌) : IsCocartesianEdge p (lift (𝟙 I) (SSet.const x) ≫ H) := by
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc]
    exact hf _ (hFCo x)
  obtain ⟨r', hr'⟩ := exists_transport_of_leftCylinder (b ≫ f₁) H hH₀ hHp hHCo
  have hrd : r'.diagram = r.diagram ≫ f₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, edgeFiberMap_fst, hr', ← leftFace_braiding]
      change intervalFace K 1 ≫ (β_ K I).hom ≫ (β_ I K).hom ≫ F ≫ f = _
      rw [SymmetricCategory.symmetry_assoc, ← Category.assoc (intervalFace K 1), hF₁, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hr'Col := (isColimitDiagram_comp_iff_of_categoricalEquivalences (he 0) r.diagram).2 hr
  let r'' : Transport p (e ≫ k) (b ≫ f₁) := (Category.comp_id (b ≫ f₁)) ▸ t'.precomp (b ≫ f₁)
  have hrd' : r''.diagram = (b ≫ f₁) ≫ t'.diagram := by
    simp [r'', Transport.diagram, Transport.precomp, Category.assoc]
  have hcol := (r'.isColimitDiagram_iff hpLoc r'').1 (hrd.symm ▸ hr'Col)
  apply isColimit_of_equal_class ?_ (hrd' ▸ hcol)
  rw [← SSet.post_functionSpaceIsoClass,
    ← SSet.post_functionSpaceIsoClass, hz]

open MarkedSSet in
set_option maxHeartbeats 600000 in
/-- Transport preservation passes from the original coCartesian fibration
to its marked extension along the actual replacement map. -/
theorem preservesSmallFilteredFiberColimits_replacement
    {A X Z B : SSet.{u}} [B.Quasicategory] {q : A ⟶ X} {p : Z ⟶ B}
    (hq : IsCocartesianFibration q) (hp : IsCartesianFibration p) {j : X.op ⟶ B}
    (hj : innerAnodyneExtensions j) (hpj : IsCartesianFibration (pullback.snd p j))
    (a : MarkedSSetOver.mk (natural (opFunctor.map q) hq) (opFunctor.map q) ⟶
      MarkedSSetOver.mk (natural (pullback.snd p j) hpj) (pullback.snd p j))
    (hFib : ∀ x : (Δ[0] : SSet.{u}) ⟶ X.op,
      SimplicialMap.IsCategoricalEquivalence
        (baseChangeMap (r := a.left.hom) (congrArg Hom.hom (Over.w a)) x))
    {κ τ : Cardinal.{v}} (h : PreservesSmallFilteredFiberColimits q κ τ) :
    PreservesSmallFilteredFiberColimits (opFunctor.map p) κ τ := by
  let k := filteredSectionsReplacementBase j
  let p' := opFunctor.map p
  let w : a.left.hom ≫ pullback.snd p j = opFunctor.map q := congrArg Hom.hom (Over.w a)
  let r : A.op ⟶ Z := a.left.hom ≫ pullback.fst p j
  let f := (opFunctorCompOpFunctorIso.app A).inv ≫ opFunctor.map r
  have hf : f ≫ p' = q ≫ k := by
    change ((opFunctorCompOpFunctorIso.app A).inv ≫ opFunctor.map r) ≫ opFunctor.map p =
      q ≫ (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map j
    rw [Category.assoc, ← Functor.map_comp, show r ≫ p = opFunctor.map q ≫ j by
      rw [Category.assoc, pullback.condition, ← Category.assoc, w],
      Functor.map_comp]
    exact (opFunctorCompOpFunctorIso.inv.naturality_assoc q (opFunctor.map j)).symm
  have hc (e : I ⟶ A) (he : IsCocartesianEdge q e) : IsCocartesianEdge p' (e ≫ f) := by
    let e' := LeanFormalizations.Quasicategories.opEdgeMap e
    have hmark : e' ∈ (natural (opFunctor.map q) hq).marked :=
      (mem_natural_marked_iff hq e').2 he
    have hcar : IsCartesianEdge p (e' ≫ r) := by
      have hm := a.left.map_mem hmark
      have hm' : e' ≫ a.left.hom ∈
          (natural (pullback.snd p j) (isCartesianFibration_of_isPullback
            (IsPullback.of_hasPullback p j) hp)).marked := hm
      apply (mem_natural_marked_iff hp _).1
      exact (mem_natural_baseChange_iff (IsPullback.of_hasPullback p j) hp _).1 hm'
    have pb : IsPullback (opFunctorCompOpFunctorIso.app Z).hom (opFunctor.map (opFunctor.map p)) p
        (opFunctorCompOpFunctorIso.app B).hom :=
      IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
    change IsCartesianEdge (opFunctor.map (opFunctor.map p))
      (LeanFormalizations.Quasicategories.opEdgeMap (e ≫ f))
    apply isCartesianEdge_of_isPullback pb
    have hfr : opFunctor.map f ≫ (opFunctorCompOpFunctorIso.app Z).hom = r := by
      dsimp only [f]
      rw [Functor.map_comp, Category.assoc]
      have hn : opFunctor.map (opFunctor.map r) ≫ (opFunctorCompOpFunctorIso.app Z).hom =
          (opFunctorCompOpFunctorIso.app A.op).hom ≫ r := opFunctorCompOpFunctorIso.hom.naturality r
      rw [hn]
      exact Iso.inv_hom_id_assoc (opFunctorCompOpFunctorIso.app A.op) r
    rw [LeanFormalizations.Quasicategories.opEdgeMap_comp, Category.assoc, hfr]
    exact hcar
  apply preservesSmallFilteredFiberColimits_of_replacement_edges (isCocartesianFibration_op_of_isCartesianFibration hp) hj
  intro e
  apply preserves_on_image_of_cocartesian_comparison hq (isCocartesianFibration_op_of_isCartesianFibration hp)
    hf hc (h e)
  intro i
  let s := stdSimplex.δ i ≫ e
  let x := SSet.yonedaEquiv s
  have hx : (SSet.const x : Δ[0] ⟶ X) = s := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hx' : (SSet.const (k.app (op ⦋0⦌) x) : Δ[0] ⟶ B.op) = stdSimplex.δ i ≫ e ≫ k := by
    rw [← SSet.const_comp, hx]
    exact Category.assoc _ _ _
  obtain ⟨m, hm, hmf⟩ := exists_categoricalEquivalences_replacementFiber j a.left.hom w hFib x
  let E := pullback.congrHom (f₁ := q) rfl hx.symm
  let F := pullback.congrHom (f₁ := p') rfl hx'
  have hE : E.hom ≫ pullback.fst q (SSet.const x) = Endpoint q e i := pullback.lift_fst _ _ _
  have hF : F.hom ≫ Endpoint p' (e ≫ k) i =
      pullback.fst p' (SSet.const (k.app (op ⦋0⦌) x)) := pullback.lift_fst _ _ _
  have heq : edgeFiberMap hf e i = E.hom ≫ m ≫ F.hom := by
    apply pullback.hom_ext
    · rw [edgeFiberMap_fst, Category.assoc, Category.assoc, hF, hmf]
      simpa only [Category.assoc, f] using
        (congrArg (fun g : endpointFiber q e i ⟶ A ↦ g ≫ f) hE).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [heq]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hm (categoricalEquivalences.of_isIso _))

end

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.4.4.2.** Over a small simplicial base with the stated
fiber hypotheses, the actual section quasicategory is filtered and
evaluation in each original strict fiber is cofinal. -/
theorem filtered_sections_and_cofinal_evaluation {Y X : SSet.{u}}
    {q : Y ⟶ X} (hq : IsCocartesianFibration q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) (hX : IsKappaSmall X τ)
    (hfib : ∀ x : X _⦋0⦌, IsKappaFiltered (pullback q (SSet.const x : Δ[0] ⟶ X)) τ)
    (hcolim : AdmitsSmallFilteredFiberColimits q κ τ)
    (htrans : PreservesSmallFilteredFiberColimits q κ τ) :
    IsKappaFiltered (sectionSpace q (𝟙 X)) τ ∧
      ∀ x : X _⦋0⦌, IsCofinal (strictFiberSectionEvaluation q x) := by
  let B := smallQuasicategoryReplacement X.op
  let j := smallQuasicategoryReplacementUnit X.op
  let : B.Quasicategory := inferInstanceAs (smallQuasicategoryReplacement X.op).Quasicategory
  have hj : innerAnodyneExtensions j := innerAnodyneExtensions_smallQuasicategoryReplacementUnit _
  have hs : IsKappaSmall B τ :=
    isKappaSmall_smallQuasicategoryReplacement_op hτ (hκ.aleph0_le.trans_lt hκτ) hX
  have hs' : IsKappaSmall B.op τ := hs.of_injective SSet.N.opEquiv SSet.N.opEquiv.injective
  obtain ⟨Z, p, hp, hpj, a, w, hFib, hLift⟩ := hq.exists_marked_based_extension_lifting hj
  have htrans' := preservesSmallFilteredFiberColimits_replacement hq hp hj hpj a hFib htrans
  exact filtered_sections_and_cofinal_evaluation_of_based_extension hq hp hj a.left.hom w hFib
    hLift hκ hτ hκτ hsharp hfib hcolim htrans' hX hs'

end HigherToposTheory
