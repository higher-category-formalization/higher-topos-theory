module

public import HigherToposTheory.Chapter5.DiagramSliceAdjunction
public import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
public import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import all LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.DiagramSliceAdjunction
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Limiting cone comparisons for adjoints on diagram slices

The proof of [HTT Lemma 5.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=377)
compares the relative slice of a natural transformation with the relative slice
on the edge between its limiting apices. Restricting the common limiting cone
cylinder to the diagram and to the apex gives the two equivalences over the
original interval.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (opEdgeMap opStdSimplexMap_bijective opEdgeMap_comp)

noncomputable section

/-- A map of coCartesian fibrations over the interval is a categorical
equivalence if it preserves coCartesian edges and is an equivalence on both strict fibers. -/
theorem categoricalEquivalences_of_cocartesianFibration_intervalFibers {X Y : SSet.{u}}
    {p : X ⟶ Δ[1]} {q : Y ⟶ Δ[1]} (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (s : X ⟶ Y) (w : s ≫ q = p)
    (hs : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ s))
    (hf : ∀ i : Fin 2, categoricalEquivalences
      (baseChangeMap w (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) :
    categoricalEquivalences s := by
  apply (categoricalEquivalences_op_iff s).1
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  let sp := SSet.opFunctor.map s
  let pp := oppositeIntervalProjection p
  let qp := oppositeIntervalProjection q
  have wp : sp ≫ qp = pp := by
    change SSet.opFunctor.map s ≫ SSet.opFunctor.map q ≫ (stdSimplex.opIso ⦋1⦌).hom =
      SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋1⦌).hom
    rw [← SSet.opFunctor.map_comp_assoc, w]
  have hp' : IsCartesianFibration pp :=
    isCartesianFibration_comp hp (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).hom)
  have hq' : IsCartesianFibration qp :=
    isCartesianFibration_comp hq (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).hom)
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers sp qp (wp.symm ▸ hp') hq'
  · intro E he
    obtain ⟨e, rfl⟩ := (opStdSimplexMap_bijective ⦋1⦌ X).2 E
    rw [wp] at he
    change IsCartesianEdge pp (opEdgeMap e) at he
    change IsCartesianEdge qp (opEdgeMap e ≫ SSet.opFunctor.map s)
    rw [← opEdgeMap_comp]
    exact (isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection q _).1
      (hs e ((isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection p e).2 he))
  · intro z
    let j := (stdSimplex.obj₀Equiv z).rev
    have hz : stdSimplex.obj₀Equiv.symm j.rev = z := by rw [show j.rev = stdSimplex.obj₀Equiv z from Fin.rev_rev _]; exact Equiv.symm_apply_apply _ _
    rw [← hz]
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    let v (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
    let r := baseChangeMap w (v j)
    let rp := baseChangeMap wp (v j.rev)
    have he : (oppositeCorrespondenceFiberIso p j).hom ≫ rp =
        SSet.opFunctor.map r ≫ (oppositeCorrespondenceFiberIso q j).hom := by
      apply pullback.hom_ext
      · change (_ ≫ rp) ≫ pullback.fst qp (v j.rev) = _
        rw [Category.assoc, baseChangeMap_fst, oppositeCorrespondenceFiberIso_hom_fst_assoc,
          Category.assoc, oppositeCorrespondenceFiberIso_hom_fst, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (SSet.opFunctor.map ·) (baseChangeMap_fst w (v j)).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have h' : categoricalEquivalences rp := by
      apply categoricalEquivalences.of_precomp _ _
        (categoricalEquivalences.of_isIso (oppositeCorrespondenceFiberIso p j).hom)
      rw [he]
      exact categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_op_iff r).2 (hf j))
        (categoricalEquivalences.of_isIso _)
    exact CartesianIntervalCorrespondence.categoricalEquivalence_of_baseChangeMap_eq wp _ h'

end
end HigherToposTheory

namespace HigherToposTheory.DiagramSliceAdjunction

noncomputable section

open AssociatedRelativeOvercategory (endpointIso endpointDiagram)
open ParametrizedFatOvercategory (restrictShape restrictShape_projection)

/-- Restriction is an equivalence of relative slices when its restrictions on
the two strict endpoint slices are equivalences. -/
theorem categoricalEquivalences_restrictShape_of_endpointFibers {K L M : SSet.{u}}
    {q : M ⟶ Δ[1]} (hq : IsCocartesianFibration q)
    (i : K ⟶ L) (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1])
    (hf : ∀ j : Fin 2,
      let p' := (i ▷ (Δ[1] : SSet.{u})) ≫ p
      let hp' : p' ≫ q = snd K Δ[1] := by rw [Category.assoc, hp, whiskerRight_snd]
      categoricalEquivalences (fatOvercategoryChange (r := endpointDiagram p' hp' j)
        (endpointDiagram p hp j) i (𝟙 _) ((Category.comp_id _).trans (endpointDiagram_restrictShape i p hp j)))) :
    categoricalEquivalences (restrictShape i q p) := by
  let p' := (i ▷ (Δ[1] : SSet.{u})) ≫ p
  have hp' : p' ≫ q = snd K Δ[1] := by rw [Category.assoc, hp, whiskerRight_snd]
  let π := AssociatedRelativeOvercategory.projection q p
  let π' := AssociatedRelativeOvercategory.projection q p'
  have hπ : IsCocartesianFibration π :=
    (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hq p hp).1
  have hπ' : IsCocartesianFibration π' :=
    (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hq p' hp').1
  let R := restrictShape i q p
  have w : R ≫ π' = π := by
    change R ≫ ParametrizedFatOvercategory.projection q p' ≫ q = _
    rw [← Category.assoc, restrictShape_projection]
  apply categoricalEquivalences_of_cocartesianFibration_intervalFibers hπ hπ' R w
  · intro e he
    exact (CocartesianParametrizedOvercategories.isCocartesianEdge_restrictShape_iff hq i p hp e).2 he
  · intro j
    let bf := baseChangeMap w (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    let s := fatOvercategoryChange (r := endpointDiagram p' hp' j) (endpointDiagram p hp j) i (𝟙 _)
      ((Category.comp_id _).trans (endpointDiagram_restrictShape i p hp j))
    have h : (endpointIso p hp j).inv ≫ bf = s ≫ (endpointIso p' hp' j).inv := by
      apply pullback.hom_ext
      · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc]
        simpa only [Category.id_comp, Category.assoc] using restrictShape_endpoint i p hp j (𝟙 _)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    apply categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso (endpointIso p hp j).inv)
    rw [show (endpointIso p hp j).inv ≫ _ = _ from h]
    exact categoricalEquivalences.comp_mem _ _ (hf j) (categoricalEquivalences.of_isIso _)


open CocartesianParametrizedOvercategories (productDiagram productFiberIso productEndpointDiagram
  isCocartesianFibration_productProjection)
open Chapter5.ArrowLimits (sJoin sJoinInr sJoinInl)
open IntervalCorrespondence (intervalFace)

private theorem categoricalEquivalences_productDiagram_restrictShape {K L C : SSet.{u}}
    [C.Quasicategory] (i : K ⟶ L) (b : L ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hf : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (simplicialOvercategoryRestrict i (p := endpointDiagram (productDiagram b) (lift_snd _ _) j) rfl)) :
    categoricalEquivalences (restrictShape i (snd C Δ[1]) (productDiagram b)) := by
  apply categoricalEquivalences_restrictShape_of_endpointFibers
    (isCocartesianFibration_productProjection C Δ[1]) i (productDiagram b) (lift_snd _ _)
  intro j
  let r : L ⟶ correspondenceFiber (snd C Δ[1]) j :=
    endpointDiagram (productDiagram b) (lift_snd _ _) j
  let r' := endpointDiagram ((i ▷ (Δ[1] : SSet.{u})) ≫ productDiagram b)
    (by rw [Category.assoc, lift_snd, whiskerRight_snd]) j
  have he : i ≫ r = r' := endpointDiagram_restrictShape i _ (lift_snd _ _) j
  let : (correspondenceFiber (snd C Δ[1]) j).Quasicategory := by
    let : InnerFibration (CocartesianParametrizedOvercategories.productFiberIso C j).hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
    exact quasicategory_of_innerFibration (CocartesianParametrizedOvercategories.productFiberIso C j).hom
  change categoricalEquivalences (fatOvercategoryChange (r := r') r i (𝟙 _)
    ((Category.comp_id _).trans he))
  generalize r' = y at he ⊢
  subst y
  exact (categoricalEquivalences_fatOvercategoryRestrict_iff i r).2
    (categoricalEquivalence_of_rlp_monomorphisms (hf j))

/-- The relative cone on the common limiting extension restricts by an
equivalence to the relative cone on the original diagram. -/
theorem LimitingCylinder.categoricalEquivalences_restrictShape_diagram {K C : SSet.{u}}
    [C.Quasicategory] {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    categoricalEquivalences (restrictShape (sJoinInr Δ[0] K) (snd C Δ[1]) (productDiagram l.cylinder)) := by
  apply categoricalEquivalences_productDiagram_restrictShape
  intro j
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  apply (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict _).1
  apply (HigherToposTheory.isLimitDiagram_iff_of_iso_right (K := K)
    (X := correspondenceFiber (snd C Δ[1]) j) (Y := C) (CocartesianParametrizedOvercategories.productFiberIso C j)
    (endpointDiagram (productDiagram l.cylinder) (lift_snd _ _) j)).1
  rw [productEndpointDiagram]
  exact l.isLimit j

/-- The relative cone on the common limiting extension restricts by an
equivalence to the relative cone at the chosen limiting apex. -/
theorem LimitingCylinder.categoricalEquivalences_restrictShape_apex {K C : SSet.{u}}
    [C.Quasicategory] {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    categoricalEquivalences (restrictShape (sJoinInl Δ[0] K) (snd C Δ[1]) (productDiagram l.cylinder)) := by
  apply categoricalEquivalences_productDiagram_restrictShape
  intro j
  let : (correspondenceFiber (snd C Δ[1]) j).Quasicategory := by
    let : InnerFibration (CocartesianParametrizedOvercategories.productFiberIso C j).hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
    exact quasicategory_of_innerFibration (CocartesianParametrizedOvercategories.productFiberIso C j).hom
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (sJoinInl Δ[0] K)
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point K) rfl


/-- The product presentation commutes with restriction of its indexing shape. -/
theorem productDiagram_restrictShape {K L C : SSet.{u}}
    (i : K ⟶ L) (b : L ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    (i ▷ Δ[1]) ≫ productDiagram b = productDiagram ((i ▷ Δ[1]) ≫ b) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [productDiagram, Category.assoc, lift_fst]
  · simp only [productDiagram, Category.assoc, lift_snd, whiskerRight_snd]

private theorem LimitingCylinder.apexParameter {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    (sJoinInl Δ[0] K ▷ Δ[1]) ≫ l.cylinder = snd Δ[0] Δ[1] ≫ l.apexEdge := by
  unfold LimitingCylinder.apexEdge
  rw [← Category.assoc, comp_lift, Category.comp_id]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, lift_fst, ← Category.assoc (snd (Δ[0] : SSet.{u}) Δ[1])]
    exact congrArg (· ≫ sJoinInl Δ[0] K) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [whiskerRight_snd, lift_snd]

section ProductEndpoints

open IntervalCorrespondence (intervalFace)
open CocartesianParametrizedOvercategories (productEndpointSliceIso)

/-- Include the thin slice at a strict endpoint of an arbitrary product parameter. -/
def productThinEndpoint {K C : SSet.{u}} (v : K ⊗ Δ[1] ⟶ C) (j : Fin 2) :
    simplicialOvercategory (intervalFace K j ≫ v) ⟶
      ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram v) :=
  fatOvercategoryComparison _ ≫ (productEndpointSliceIso v j).inv ≫
    (endpointIso (productDiagram v) (lift_snd _ _) j).inv ≫ pullback.fst _ _

theorem productSliceEndpoint_eq_productThinEndpoint {K C : SSet.{u}} {p q x : K ⟶ C}
    {b : SSet.Homotopy p q} (j : Fin 2) (h : intervalFace K j ≫ b.h = x) :
    productSliceEndpoint (b := b) j h =
      eqToHom (congrArg simplicialOvercategory h.symm) ≫ productThinEndpoint b.h j := by
  subst x
  simp only [productThinEndpoint, productSliceEndpoint, eqToHom_refl, Category.id_comp]

private theorem productEndpointComparison_cone {K C Z : SSet.{u}} (v : K ⊗ Δ[1] ⟶ C) (j : Fin 2)
    (a : Z ⟶ simplicialOvercategory (intervalFace K j ≫ v)) :
    (fatOvercategoryHomEquiv _ Z
      (a ≫ fatOvercategoryComparison _ ≫ (productEndpointSliceIso v j).inv)).val =
    fatJoinComparison Z K ≫ (simplicialOvercategoryHomEquiv _ Z a).val ≫
      (CocartesianParametrizedOvercategories.productFiberIso C j).inv := by
  conv_lhs => rw [← Category.assoc a, productEndpointSliceIso, fatOvercategoryHomEquiv_change,
    fatJoin.map_id, Category.id_comp, fatOvercategoryHomEquiv_comparison, Category.assoc]

private theorem endpointIso_parameter_congr {L M Z : SSet.{u}} {q : M ⟶ Δ[1]}
    {p p' : L ⊗ Δ[1] ⟶ M} (hp : p ≫ q = snd L Δ[1]) (hp' : p' ≫ q = snd L Δ[1])
    (j : Fin 2) (h : p = p') (a : Z ⟶ fatOvercategory (endpointDiagram p hp j)) :
    (a ≫ (endpointIso p hp j).inv ≫ pullback.fst _ _) ≫
      eqToHom (congrArg (ParametrizedFatOvercategory.obj q) h) =
    (a ≫ eqToHom (congrArg fatOvercategory (show
      endpointDiagram p hp j = endpointDiagram p' hp' j by subst p'; rfl))) ≫
      (endpointIso p' hp' j).inv ≫ pullback.fst _ _ := by
  subst p'
  simp only [eqToHom_refl, Category.comp_id]

private theorem fatOvercategoryHomEquiv_transport {K C Z : SSet.{u}} {a b : K ⟶ C}
    (h : a = b) (v : Z ⟶ fatOvercategory a) :
    (fatOvercategoryHomEquiv b Z (v ≫ eqToHom (congrArg fatOvercategory h))).val =
      (fatOvercategoryHomEquiv a Z v).val := by
  subst b
  rw [eqToHom_refl, Category.comp_id]

/-- Restriction of a product slice commutes with the inclusions of the original
thin endpoint slices. -/
theorem productThinEndpoint_restrict {K L C : SSet.{u}}
    (i : K ⟶ L) (v : L ⊗ Δ[1] ⟶ C) (j : Fin 2) :
    let v' := (i ▷ (Δ[1] : SSet.{u})) ≫ v
    let h : i ≫ (intervalFace L j ≫ v) = intervalFace K j ≫ v' := by
      rw [← face_whiskerRight_assoc]
    (productThinEndpoint v j ≫ restrictShape i (snd C Δ[1]) (productDiagram v)) ≫
      eqToHom (congrArg (ParametrizedFatOvercategory.obj (snd C Δ[1])) (productDiagram_restrictShape i v)) =
    simplicialOvercategoryRestrict i h ≫ productThinEndpoint v' j := by
  let v' := (i ▷ (Δ[1] : SSet.{u})) ≫ v
  have h : i ≫ (intervalFace L j ≫ v) = intervalFace K j ≫ v' := by rw [← face_whiskerRight_assoc]
  let q := snd C (Δ[1] : SSet.{u})
  let p := productDiagram v
  let p₁ := (i ▷ (Δ[1] : SSet.{u})) ≫ p
  let p₂ := productDiagram v'
  have hp : p ≫ q = snd L Δ[1] := lift_snd _ _
  have hp₁ : p₁ ≫ q = snd K Δ[1] := by rw [Category.assoc, hp, whiskerRight_snd]
  have hp₂ : p₂ ≫ q = snd K Δ[1] := lift_snd _ _
  let E := simplicialOvercategory (intervalFace L j ≫ v)
  let a : E ⟶ fatOvercategory (endpointDiagram p hp j) :=
    fatOvercategoryComparison _ ≫ (productEndpointSliceIso v j).inv
  let b : E ⟶ fatOvercategory (endpointDiagram p₁ hp₁ j) :=
    a ≫ fatOvercategoryChange (r := endpointDiagram p₁ hp₁ j) (endpointDiagram p hp j) i (𝟙 _)
      ((Category.comp_id _).trans (endpointDiagram_restrictShape i p hp j))
  have hp₁₂ : p₁ = p₂ := productDiagram_restrictShape i v
  have hab : endpointDiagram p₁ hp₁ j = endpointDiagram p₂ hp₂ j := by
    have hh : p₁ = p₂ := hp₁₂
    cases hh
    rfl
  let c : E ⟶ fatOvercategory (endpointDiagram p₂ hp₂ j) :=
    simplicialOvercategoryRestrict i h ≫ fatOvercategoryComparison _ ≫ (productEndpointSliceIso v' j).inv
  have hc : b ≫ eqToHom (congrArg fatOvercategory hab) = c := by
    apply (fatOvercategoryHomEquiv _ E).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_transport hab]
    change (fatOvercategoryHomEquiv _ E (a ≫ fatOvercategoryChange _ i (𝟙 _) _)).val = _
    rw [fatOvercategoryHomEquiv_change, Category.comp_id]
    have ha := productEndpointComparison_cone v j (𝟙 E)
    simp only [Category.id_comp] at ha
    rw [ha]
    change _ = (fatOvercategoryHomEquiv _ E
      (simplicialOvercategoryRestrict i h ≫ fatOvercategoryComparison _ ≫ (productEndpointSliceIso v' j).inv)).val
    rw [productEndpointComparison_cone, ← Category.id_comp (simplicialOvercategoryRestrict i h),
      simplicialOvercategoryHomEquiv_restrict]
    simp only [Category.assoc, fatJoinComparison_naturality_assoc]
    rfl
  have hR := restrictShape_endpoint i p hp j a
  change ((a ≫ (endpointIso p hp j).inv ≫ pullback.fst _ _) ≫ restrictShape i q p) ≫
    eqToHom (congrArg (ParametrizedFatOvercategory.obj q) hp₁₂) =
    simplicialOvercategoryRestrict i h ≫ productThinEndpoint v' j
  rw [hR]
  have he := endpointIso_parameter_congr hp₁ hp₂ j hp₁₂ b
  rw [he, hc]
  simp only [c, productThinEndpoint, Category.assoc]
  rfl


end ProductEndpoints

/-- The first restriction sends the chosen extension to the actual mate parameter. -/
def LimitingCylinder.diagramSliceComparison {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram l.cylinder) ⟶
      ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram b) :=
  restrictShape (sJoinInr Δ[0] K) (snd C Δ[1]) (productDiagram l.cylinder) ≫
    eqToHom (congrArg (ParametrizedFatOvercategory.obj (snd C Δ[1]))
      ((productDiagram_restrictShape _ _).trans (congrArg productDiagram l.diagram)))

/-- The second restriction keeps the actual chosen apex edge. -/
def LimitingCylinder.apexSliceComparison {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram l.cylinder) ⟶
      ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram (snd Δ[0] Δ[1] ≫ l.apexEdge)) :=
  restrictShape (sJoinInl Δ[0] K) (snd C Δ[1]) (productDiagram l.cylinder) ≫
    eqToHom (congrArg (ParametrizedFatOvercategory.obj (snd C Δ[1]))
      ((productDiagram_restrictShape _ _).trans (congrArg productDiagram l.apexParameter)))

/-- The relative comparison to the original mate parameter is a categorical equivalence. -/
theorem LimitingCylinder.categoricalEquivalences_diagramSliceComparison {K C : SSet.{u}} [C.Quasicategory]
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    categoricalEquivalences l.diagramSliceComparison :=
  categoricalEquivalences.comp_mem _ _ l.categoricalEquivalences_restrictShape_diagram
    (categoricalEquivalences.of_isIso _)

/-- The relative comparison to the actual apex parameter is a categorical equivalence. -/
theorem LimitingCylinder.categoricalEquivalences_apexSliceComparison {K C : SSet.{u}} [C.Quasicategory]
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    categoricalEquivalences l.apexSliceComparison :=
  categoricalEquivalences.comp_mem _ _ l.categoricalEquivalences_restrictShape_apex
    (categoricalEquivalences.of_isIso _)


@[reassoc]
private theorem eqToHom_shapeProjection {K M S : SSet.{u}} (q : M ⟶ S) {p p' : K ⊗ S ⟶ M}
    (h : p = p') :
    eqToHom (congrArg (ParametrizedFatOvercategory.obj q) h) ≫
      ParametrizedFatOvercategory.projection q p' = ParametrizedFatOvercategory.projection q p := by
  subst p'
  rw [eqToHom_refl, Category.id_comp]

/-- The relative diagram comparison is over the actual interval. -/
theorem LimitingCylinder.diagramSliceComparison_over {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    l.diagramSliceComparison ≫
      AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram b) =
    AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram l.cylinder) := by
  have he := eqToHom_shapeProjection_assoc (snd C Δ[1])
    ((productDiagram_restrictShape (sJoinInr Δ[0] K) l.cylinder).trans
      (congrArg productDiagram l.diagram)) (snd C Δ[1])
  simp only [diagramSliceComparison, AssociatedRelativeOvercategory.projection, Category.assoc, he,
    ParametrizedFatOvercategory.restrictShape_projection_assoc]

/-- The relative apex comparison is over the actual interval. -/
theorem LimitingCylinder.apexSliceComparison_over {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    l.apexSliceComparison ≫ AssociatedRelativeOvercategory.projection (snd C Δ[1])
      (productDiagram (snd Δ[0] Δ[1] ≫ l.apexEdge)) =
    AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram l.cylinder) := by
  have he := eqToHom_shapeProjection_assoc (snd C Δ[1])
    ((productDiagram_restrictShape (sJoinInl Δ[0] K) l.cylinder).trans
      (congrArg productDiagram l.apexParameter)) (snd C Δ[1])
  simp only [apexSliceComparison, AssociatedRelativeOvercategory.projection, Category.assoc, he,
    ParametrizedFatOvercategory.restrictShape_projection_assoc]


section ApexArrowComparison

open ParametrizedFatOvercategory (assemble assemble_path assemble_path_assoc assemble_projection assemble_projection_assoc baseValues
  boundaryExp_hom_ext constExp constExp_eval constExp_natural endValues
  eval_boundaryPair₀ eval_boundaryPair₁ j pre_eval v₀ v₁ obj obj_hom_ext path
  path_base path_eval₀ path_eval₁ projection)
open SliceAdjunction (Along alongConditions alongValues alongProjection alongFree alongPath_over
  alongPath_fixed along_hom_ext alongPath alongLift alongLift_projection alongPath_lift
  arrowCylinder arrowCylinder_endpoint alongPath_natural toArrow)
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint)

private abbrev P : SSet.{u} := Δ[0]
private abbrev I : SSet.{u} := Δ[1]
private abbrev pt : P.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private theorem pointEval_constExp (X : SSet.{u}) : evalAtVertex pt X ≫ constExp P X = 𝟙 _ := by
  apply uncurry_injective
  rw [constExp, ← curry_natural_left, uncurry_curry, whiskerLeft_snd, comp_evalAtVertex]
  have h := uncurry_natural_left (snd P ((ihom P).obj X)) (𝟙 ((ihom P).obj X))
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc]
  have hw : lift (const pt) (𝟙 (P ⊗ (ihom P).obj X)) ≫ (P ◁ snd P ((ihom P).obj X)) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [hw, Category.id_comp]

private def pointExpIso (X : SSet.{u}) : X ≅ (ihom (Δ[0] : SSet.{u})).obj X where
  hom := constExp P X
  inv := evalAtVertex pt X
  hom_inv_id := constExp_eval pt
  inv_hom_id := pointEval_constExp X

private theorem along_arrow_color {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) :
    pullback.fst (alongConditions q 1) (alongValues e) ≫ (ihom I).map q =
      alongProjection q e 1 ≫ constExp I I := by
  have h : toArrow (fst I I) = constExp I I := by
    rw [toArrow, constExp, braiding_hom_fst]
  rw [← h]
  simpa only [alongConditions, alongValues, Category.assoc, lift_fst] using
    congrArg (· ≫ fst ((ihom I).obj I) M)
      (pullback.condition (f := alongConditions q 1) (g := alongValues e))

private theorem along_arrow_target {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) :
    pullback.fst (alongConditions q 1) (alongValues e) ≫ arrowEndpoint M 1 =
      alongProjection q e 1 ≫ e := by
  simpa only [alongConditions, alongValues, Category.assoc, lift_snd] using
    congrArg (· ≫ snd ((ihom I).obj I) M)
      (pullback.condition (f := alongConditions q 1) (g := alongValues e))

private theorem alongFree_over {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) :
    alongFree q e 1 ≫ q = alongProjection q e 1 := by
  rw [alongFree, Category.assoc, ← LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
    ← Category.assoc, along_arrow_color]
  have h : constExp I I ≫ arrowEndpoint I (1 : Fin 2).rev = 𝟙 I := constExp_eval _
  rw [Category.assoc, h, Category.comp_id]

private theorem relativePoint_base {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) :
    path q (snd P I ≫ e) ≫ (ihom I).map (pointExpIso M).inv ≫ (ihom I).map q =
      projection q (snd P I ≫ e) ≫ q ≫ constExp I I := by
  change path q (snd P I ≫ e) ≫ (ihom I).map (evalAtVertex pt M) ≫ (ihom I).map q = _
  rw [← Functor.map_comp, ← ihom_map_comp_evalAtVertex pt q,
    Functor.map_comp, ← Category.assoc, path_base]
  simp only [baseValues, Category.assoc, constExp_natural, reassoc_of% (constExp_eval pt)]

private theorem relativePoint_target {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) :
    path q (snd P I ≫ e) ≫ (ihom I).map (pointExpIso M).inv ≫ arrowEndpoint M 1 =
      projection q (snd P I ≫ e) ≫ q ≫ e := by
  change path q (snd P I ≫ e) ≫ (ihom I).map (pointExpIso M).inv ≫ evalAtVertex (j.app _ v₁) M = _
  rw [ihom_map_comp_evalAtVertex, ← Category.assoc, path_eval₁]
  have he : curry (snd P I ≫ e) ≫ evalAtVertex pt M = e := by
    rw [comp_evalAtVertex, uncurry_curry, lift_snd_assoc, Category.id_comp]
  simp only [Category.assoc, pointExpIso, he]

private def relativePointToAlong {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) :
    obj q (snd P I ≫ e) ⟶ Along q e 1 :=
  pullback.lift (path q (snd P I ≫ e) ≫ (ihom I).map (pointExpIso M).inv)
    (projection q (snd P I ≫ e) ≫ q) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [alongConditions, alongValues, Category.assoc, lift_fst, relativePoint_base]
        rw [toArrow, constExp, braiding_hom_fst]
      · simp only [alongConditions, alongValues, Category.assoc, lift_snd, relativePoint_target])

private def relativePointFromAlong {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) :
    Along q e 1 ⟶ obj q (snd P I ≫ e) :=
  assemble (alongFree q e 1)
    (pullback.fst _ _ ≫ (ihom I).map (pointExpIso M).hom) (by
      apply boundaryExp_hom_ext
      · rw [Category.assoc, Category.assoc, pre_eval, ihom_map_comp_evalAtVertex,
          Category.assoc, endValues, eval_boundaryPair₀]
        rfl
      · rw [Category.assoc, Category.assoc, pre_eval, ihom_map_comp_evalAtVertex,
          Category.assoc, endValues, eval_boundaryPair₁]
        simp only [reassoc_of% alongFree_over, curry_natural_right]
        change pullback.fst _ _ ≫ arrowEndpoint M 1 ≫ constExp P M =
          alongProjection q e 1 ≫ constExp P I ≫ (ihom P).map e
        rw [reassoc_of% (along_arrow_target q e), constExp_natural])
    (by
      rw [Category.assoc, ← Functor.map_comp, show (pointExpIso M).hom ≫ (ihom P).map q =
        q ≫ (pointExpIso I).hom from constExp_natural P q, Functor.map_comp,
        ← Category.assoc, along_arrow_color, baseValues, reassoc_of% alongFree_over]
      simp only [Category.assoc, constExp_natural, pointExpIso])

/-- The relative slice of a single moving point is the interval of actual arrows
with that point as target. -/
private def relativePointAlongIso {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) :
    obj q (snd P I ≫ e) ≅ Along q e 1 where
  hom := relativePointToAlong q e
  inv := relativePointFromAlong q e
  hom_inv_id := by
    apply obj_hom_ext
    · simp only [relativePointFromAlong, Category.assoc, assemble_projection, alongFree, relativePointToAlong,
        pullback.lift_fst_assoc, Category.id_comp]
      change path q (snd P I ≫ e) ≫ (ihom I).map (pointExpIso M).inv ≫ evalAtVertex (j.app _ v₀) M = _
      rw [ihom_map_comp_evalAtVertex, ← Category.assoc, path_eval₀]
      simp only [Category.assoc, pointExpIso, constExp_eval pt, Category.comp_id]
    · simp only [relativePointFromAlong, Category.assoc, assemble_path, relativePointToAlong, pullback.lift_fst_assoc,
        Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id]
      rw [CategoryTheory.Functor.map_id (ihom I), Category.comp_id]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [relativePointFromAlong, relativePointToAlong, Category.assoc, pullback.lift_fst,
        assemble_path_assoc, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id]
      rw [CategoryTheory.Functor.map_id (ihom I), Category.comp_id]
    · simp only [relativePointFromAlong, relativePointToAlong, Category.assoc, pullback.lift_snd,
        assemble_projection_assoc, Category.id_comp, alongFree_over]


private abbrev ArrowAlong {C : SSet.{u}} (e : I ⟶ C) := pullback (arrowEndpoint C 1) e

private abbrev productEdge {C : SSet.{u}} (e : I ⟶ C) : I ⟶ C ⊗ I := lift e (𝟙 I)

private def productAlongToArrow {C : SSet.{u}} (e : I ⟶ C) :
    Along (snd C I) (productEdge e) 1 ⟶ ArrowAlong e :=
  pullback.lift (pullback.fst _ _ ≫ (ihom I).map (fst C I)) (alongProjection (snd C I) (productEdge e) 1)
    (by
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
        ← Category.assoc, along_arrow_target, Category.assoc, lift_fst])

private def arrowToProductAlong {C : SSet.{u}} (e : I ⟶ C) :
    ArrowAlong e ⟶ Along (snd C I) (productEdge e) 1 :=
  alongLift (pullback.snd _ _)
    (lift (arrowCylinder (pullback.fst _ _)) (fst _ _ ≫ pullback.snd _ _)) (lift_snd _ _)
    (by
      rw [comp_lift, arrowCylinder_endpoint, pullback.condition, lift_fst_assoc, Category.id_comp, comp_lift,
        Category.comp_id])

private theorem productAlongToArrow_snd {C : SSet.{u}} (e : I ⟶ C) :
    productAlongToArrow e ≫ pullback.snd _ _ = alongProjection (snd C I) (productEdge e) 1 :=
  pullback.lift_snd ..

private theorem productAlongToArrow_cylinder {C : SSet.{u}} (e : I ⟶ C) :
    arrowCylinder (productAlongToArrow e ≫ pullback.fst _ _) =
      alongPath (𝟙 (Along (snd C I) (productEdge e) 1)) ≫ fst C I := by
  rw [productAlongToArrow, pullback.lift_fst, alongPath, Category.id_comp]
  unfold arrowCylinder
  rw [uncurry_natural_right, Category.assoc]

/-- The relative interval of arrows into a section in a product is the
ordinary arrow-target pullback along that section's first coordinate. -/
private def productAlongIso {C : SSet.{u}} (e : I ⟶ C) : Along (snd C I) (productEdge e) 1 ≅ ArrowAlong e where
  hom := productAlongToArrow e
  inv := arrowToProductAlong e
  hom_inv_id := by
    apply along_hom_ext
    · rw [Category.assoc, arrowToProductAlong, alongLift_projection, productAlongToArrow_snd, Category.id_comp]
    · rw [alongPath_natural, arrowToProductAlong, alongPath_lift, comp_lift]
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, ← SliceAdjunction.arrowCylinder_naturality, productAlongToArrow_cylinder]
      · rw [lift_snd, whiskerRight_fst_assoc, productAlongToArrow_snd, alongPath_over, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (Function.LeftInverse.injective SliceAdjunction.toArrow_arrowCylinder)
      rw [Category.assoc, Category.id_comp]
      calc
        _ = (arrowToProductAlong e ▷ I) ≫ arrowCylinder (productAlongToArrow e ≫ pullback.fst _ _) :=
          SliceAdjunction.arrowCylinder_naturality ..
        _ = (arrowToProductAlong e ▷ I) ≫ alongPath (𝟙 (Along (snd C I) (productEdge e) 1)) ≫ fst C I := by
          rw [productAlongToArrow_cylinder]
        _ = alongPath (arrowToProductAlong e) ≫ fst C I := by
          rw [← Category.assoc, ← alongPath_natural, Category.comp_id]
        _ = _ := by rw [arrowToProductAlong, alongPath_lift, lift_fst]
    · rw [Category.assoc, productAlongToArrow_snd, arrowToProductAlong, alongLift_projection, Category.id_comp]


private theorem pointProductParameter {C : SSet.{u}} (e : I ⟶ C) :
    productDiagram (snd P I ≫ e) = snd P I ≫ productEdge e := by
  rw [productDiagram, productEdge, comp_lift, Category.comp_id]

/-- The relative overcategory of the actual moving apex is isomorphic to the
arrow-target pullback along the original apex edge. -/
def apexPointArrowIso {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C) :
    obj (snd C Δ[1]) (productDiagram (snd Δ[0] Δ[1] ≫ e)) ≅
      pullback (arrowEndpoint C 1) e :=
  eqToIso (congrArg (obj (snd C I)) (pointProductParameter e)) ≪≫
    relativePointAlongIso (snd C I) (productEdge e) ≪≫ productAlongIso e

/-- The apex-arrow isomorphism lies over the original interval. -/
theorem apexPointArrowIso_over {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C) :
    (apexPointArrowIso e).hom ≫ pullback.snd (arrowEndpoint C 1) e =
      AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram (snd Δ[0] Δ[1] ≫ e)) := by
  have hw : (relativePointAlongIso (snd C I) (productEdge e)).hom ≫
      alongProjection (snd C I) (productEdge e) 1 =
        projection (snd C I) (snd P I ≫ productEdge e) ≫ snd C I := pullback.lift_snd ..
  simp only [apexPointArrowIso, Iso.trans_hom, Category.assoc, productAlongIso,
    productAlongToArrow_snd, hw, eqToIso.hom, AssociatedRelativeOvercategory.projection]
  exact eqToHom_shapeProjection_assoc (snd C I) (pointProductParameter e) (snd C I)


/-- The product relative slice of the actual transformation has Cartesian lifts
when both endpoint limits and pullbacks exist. -/
theorem LimitingCylinder.isCartesianFibration_productDiagram {K C : SSet.{u}} [C.Quasicategory]
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    IsCartesianFibration (AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram b)) := by
  let π := AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram b)
  let πL := AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram l.cylinder)
  let πA := AssociatedRelativeOvercategory.projection (snd C Δ[1])
    (productDiagram (snd Δ[0] Δ[1] ≫ l.apexEdge))
  let e := l.apexEdge
  have hq := CocartesianParametrizedOvercategories.isCocartesianFibration_productProjection C Δ[1]
  have hp : categoricalFibrations π :=
    ((CocartesianParametrizedOvercategories.isCocartesianFibration_projection hq _ (lift_snd _ _)).1).categoricalFibrations
  have hpL : categoricalFibrations πL :=
    ((CocartesianParametrizedOvercategories.isCocartesianFibration_projection hq _ (lift_snd _ _)).1).categoricalFibrations
  have hpA : categoricalFibrations πA :=
    ((CocartesianParametrizedOvercategories.isCocartesianFibration_projection hq _ (lift_snd _ _)).1).categoricalFibrations
  have hA : IsCartesianFibration πA := by
    let qA := pullback.snd (arrowEndpoint C 1) e
    have hqA := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) e)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPB)
    have wA : (apexPointArrowIso e).hom ≫ qA = πA := apexPointArrowIso_over e
    rw [← wA]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso (apexPointArrowIso e).hom) hqA
  have hL : IsCartesianFibration πL := by
    have wL : l.apexSliceComparison ≫ πA = πL := l.apexSliceComparison_over
    rw [← wL]
    exact (CartesianIntervalCorrespondence.isCartesianFibration_iff_of_equivalence_over _ πA hpA
      (wL.symm ▸ hpL) l.categoricalEquivalences_apexSliceComparison).2 hA
  exact (CartesianIntervalCorrespondence.isCartesianFibration_iff_of_equivalence_over _ π hp
    (l.diagramSliceComparison_over.symm ▸ hpL) l.categoricalEquivalences_diagramSliceComparison).1
    (l.diagramSliceComparison_over.symm ▸ hL)


open IntervalCorrespondence (intervalEdge intervalFace)

/-- The selected pullback family gives the Cartesian cylinder over the actual
apex edge. -/
def PullbackAlong.apexArrowCylinder {K C : SSet.{u}} {p q : K ⟶ C} {b : SSet.Homotopy p q}
    (B : PullbackAlong b) :
    SliceAdjunction.ArrowSlice
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ B.limits.apexEdge) ⊗ Δ[1] ⟶
      pullback (arrowEndpoint C 1) B.limits.apexEdge :=
  pullback.lift B.squares.squares (snd _ Δ[1]) B.squares.over

/-- The Cartesian cylinder projects to the specified pullback squares. -/
theorem PullbackAlong.apexArrowCylinder_fst {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.apexArrowCylinder ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge = B.squares.squares :=
  pullback.lift_fst ..

/-- At the initial apex, the cylinder is the original chosen pullback map
on arrows. -/
theorem PullbackAlong.apexArrowCylinder_source {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    intervalFace _ 0 ≫ B.apexArrowCylinder ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge =
      B.arrowPullback ≫ pullback.fst _ _ := by
  rw [B.apexArrowCylinder_fst, B.squares.source]

/-- The final apex sees the original input arrow. -/
theorem PullbackAlong.apexArrowCylinder_target {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    intervalFace _ 1 ≫ B.apexArrowCylinder ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge =
      pullback.fst _ _ := by
  rw [B.apexArrowCylinder_fst, B.squares.target]

/-- The coherent family on the actual apex gives Cartesian edges with respect
to its original interval of arrows. -/
theorem PullbackAlong.apexArrowCylinder_cartesian {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c)
    (x : (SliceAdjunction.ArrowSlice
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ B.limits.apexEdge)) _⦋0⦌) :
    IsCartesianEdge (pullback.snd (arrowEndpoint C 1) B.limits.apexEdge)
      (intervalEdge x ≫ B.apexArrowCylinder) := by
  apply ((isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPB).isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback (arrowEndpoint C 1) B.limits.apexEdge) _).2
  rw [Category.assoc, B.apexArrowCylinder_fst]
  exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (B.squares.isLimit x)


section ApexEndpoint

open AssociatedRelativeOvercategory (endpointDiagram)
open CocartesianParametrizedOvercategories (productEndpointSliceIso)
open IntervalCorrespondence (intervalFace)
open SliceAdjunction (toArrowSlice fatPointCylinder pointMap)
open ParametrizedFatOvercategory (path)

private theorem eqToHom_shapePath {K M S : SSet.{u}} (q : M ⟶ S) {p p' : K ⊗ S ⟶ M}
    (h : p = p') :
    eqToHom (congrArg (ParametrizedFatOvercategory.obj q) h) ≫ path q p' = path q p := by
  subst p'
  rw [eqToHom_refl, Category.id_comp]

private theorem apexPointArrowIso_fst {C : SSet.{u}} (e : I ⟶ C) :
    (apexPointArrowIso e).hom ≫ pullback.fst (arrowEndpoint C 1) e =
      path (snd C I) (productDiagram (snd P I ≫ e)) ≫
        (ihom I).map (evalAtVertex pt (C ⊗ I)) ≫ (ihom I).map (fst C I) := by
  have h := reassoc_of% (eqToHom_shapePath (snd C I) (pointProductParameter e))
  simp only [apexPointArrowIso, Iso.trans_hom, eqToIso.hom, relativePointAlongIso,
    productAlongIso, productAlongToArrow, relativePointToAlong, Category.assoc,
    pullback.lift_fst, pullback.lift_fst_assoc, h, pointExpIso]

/-- The homotopy on a point with the original apex edge as its parameter. -/
@[expose]
def apexPointHomotopy {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.Homotopy (X := (Δ[0] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ e)
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ e) where
  h := snd (Δ[0] : SSet.{u}) Δ[1] ≫ e
  h₀ := lift_snd_assoc ..
  h₁ := lift_snd_assoc ..
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

private theorem pointCylinderCoordinates (T : SSet.{u}) :
    (lift (𝟙 T) (pointMap T) ▷ I) ≫ coneCylinderCoordinates T P =
      (β_ T I).hom ≫ lift (const pt) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [coneCylinderCoordinates, Category.assoc, lift_snd_assoc, lift_fst,
        whiskerRight_snd, Category.id_comp, braiding_hom_fst]
    · simp only [coneCylinderCoordinates, Category.assoc, lift_snd,
        whiskerRight_fst_assoc, lift_fst,
        braiding_hom_snd, Category.comp_id]

/-- On each strict endpoint the apex-arrow comparison restricts to the usual
thin-slice arrow comparison into the specified apex. -/
theorem apexPointArrowIso_endpoint {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C) (j : Fin 2) :
    productSliceEndpoint (b := apexPointHomotopy e) j
      (show intervalFace (Δ[0] : SSet.{u}) j ≫ (apexPointHomotopy e).h =
        SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ e from lift_snd_assoc ..) ≫
      (apexPointArrowIso e).hom ≫ pullback.fst _ _ =
    toArrowSlice ((SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e) ≫ pullback.fst _ _ := by
  let c : P ⟶ C := SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ e
  let T := simplicialOvercategory c
  let b := apexPointHomotopy e
  have hc : intervalFace P j ≫ b.h = c := lift_snd_assoc ..
  let a := fatOvercategoryComparison c ≫ eqToHom (congrArg fatOvercategory hc.symm) ≫ (productEndpointSliceIso b.h j).inv
  let A := endpointConeMap (productDiagram b.h) (lift_snd _ _) j a
  have ha : (fatOvercategoryHomEquiv _ T a).val =
      fatJoinComparison T P ≫ (simplicialOvercategoryHomEquiv c T (𝟙 _)).val ≫
        (CocartesianParametrizedOvercategories.productFiberIso C j).inv :=
    productSliceEndpoint_extension (b := b) j hc
  change A.left ≫ (apexPointArrowIso e).hom ≫ pullback.fst _ _ = toArrowSlice c ≫ pullback.fst _ _
  have ht := SliceAdjunction.toArrowSlice_probe c (𝟙 T)
  rw [Category.id_comp] at ht
  rw [apexPointArrowIso_fst, ht]
  apply (Function.LeftInverse.injective SliceAdjunction.toArrow_arrowCylinder)
  rw [SliceAdjunction.arrowCylinder_toArrow]
  let w := A.left ≫ path (snd C I) (productDiagram b.h)
  let F := (fatOvercategoryHomEquiv _ T a).val
  let i := pullback.fst (snd C I) (SSet.const (stdSimplex.obj₀Equiv.symm j) : P ⟶ I)
  let k := lift (𝟙 T) (pointMap T) ▷ I
  have hw : coneCylinderCoordinates T P ≫ uncurry (uncurry w) =
      fatJoinCylinder T P ≫ F ≫ i :=
    endpointConeMap_path (productDiagram b.h) (lift_snd _ _) j a
  have hstep : (β_ T I).hom ≫ uncurry ((w ≫ (ihom I).map (evalAtVertex pt (C ⊗ I))) ≫
      (ihom I).map (fst C I)) = k ≫ fatJoinCylinder T P ≫ F ≫ i ≫ fst C I := by
    rw [uncurry_natural_right, uncurry_natural_right, comp_evalAtVertex]
    calc
      _ = ((β_ T I).hom ≫ lift (SSet.const pt) (𝟙 _)) ≫ uncurry (uncurry w) ≫ fst C I := by
        simp only [Category.assoc]
      _ = k ≫ (coneCylinderCoordinates T P ≫ uncurry (uncurry w)) ≫ fst C I := by
        rw [← pointCylinderCoordinates T]
        simp only [Category.assoc, k]
      _ = _ := by rw [hw]; simp only [Category.assoc]
  have htail : (CocartesianParametrizedOvercategories.productFiberIso C j).inv ≫ i ≫ fst C I = 𝟙 C := by
    change (CocartesianParametrizedOvercategories.productFiberIso C j).inv ≫
      (CocartesianParametrizedOvercategories.productFiberIso C j).hom = _
    exact (CocartesianParametrizedOvercategories.productFiberIso C j).inv_hom_id
  change (β_ T I).hom ≫ uncurry ((w ≫
    (ihom I).map (evalAtVertex pt (C ⊗ I))) ≫ (ihom I).map (fst C I)) =
    fatPointCylinder T ≫ fatJoinComparison T P ≫ (simplicialOvercategoryHomEquiv c T (𝟙 _)).val
  rw [hstep]
  change k ≫ fatJoinCylinder T P ≫ (fatOvercategoryHomEquiv _ T a).val ≫ i ≫ fst C I = _
  rw [ha]
  simp only [Category.assoc, htail, Category.comp_id, fatPointCylinder, k]


end ApexEndpoint

end ApexArrowComparison

section LimitingEndpoints

open IntervalCorrespondence (intervalFace)
open SliceAdjunction (ArrowSlice toArrowSlice)

private theorem productThinEndpoint_restrict_to {K L C : SSet.{u}}
    (i : K ⟶ L) (v : L ⊗ Δ[1] ⟶ C) (j : Fin 2) {v' : K ⊗ Δ[1] ⟶ C}
    (h : (i ▷ Δ[1]) ≫ v = v') :
    (productThinEndpoint v j ≫ restrictShape i (snd C Δ[1]) (productDiagram v)) ≫
      eqToHom (congrArg (ParametrizedFatOvercategory.obj (snd C Δ[1]))
        ((productDiagram_restrictShape i v).trans (congrArg productDiagram h))) =
    simplicialOvercategoryRestrict i
      ((face_whiskerRight_assoc i j v).symm.trans (congrArg (intervalFace K j ≫ ·) h)) ≫
      productThinEndpoint v' j := by
  subst v'
  exact productThinEndpoint_restrict i v j

/-- Restriction to the original diagram commutes with the thin inclusions
on the chosen limiting cone. -/
theorem LimitingCylinder.diagramSliceComparison_endpoint {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (l : LimitingCylinder b.h) (j : Fin 2) {x : K ⟶ C}
    (hx : intervalFace K j ≫ b.h = x) :
    productThinEndpoint l.cylinder j ≫ l.diagramSliceComparison =
      simplicialOvercategoryRestrict (sJoinInr Δ[0] K) ((l.endpoint_diagram j).trans hx) ≫
        productSliceEndpoint (b := b) j hx := by
  subst x
  rw [diagramSliceComparison, ← Category.assoc, productThinEndpoint_restrict_to _ _ j l.diagram,
    productSliceEndpoint_eq_productThinEndpoint, eqToHom_refl, Category.id_comp]

/-- Restriction to the limiting apex commutes with the thin inclusions
on the chosen limiting cone. -/
theorem LimitingCylinder.apexSliceComparison_endpoint {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) (j : Fin 2) :
    productThinEndpoint l.cylinder j ≫ l.apexSliceComparison =
      simplicialOvercategoryRestrict (sJoinInl Δ[0] K) (l.endpoint_apex j).symm ≫
        productSliceEndpoint (b := apexPointHomotopy l.apexEdge) j
          (show intervalFace (Δ[0] : SSet.{u}) j ≫ (apexPointHomotopy l.apexEdge).h =
            SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ l.apexEdge from lift_snd_assoc ..) := by
  rw [apexSliceComparison, ← Category.assoc, productThinEndpoint_restrict_to _ _ j l.apexParameter,
    productSliceEndpoint_eq_productThinEndpoint]
  have h : intervalFace (Δ[0] : SSet.{u}) j ≫ (apexPointHomotopy l.apexEdge).h =
    SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ l.apexEdge := lift_snd_assoc ..
  change _ = _ ≫ eqToHom (congrArg simplicialOvercategory h.symm) ≫ _
  have he : eqToHom (congrArg simplicialOvercategory h.symm) = 𝟙 _ := by
    rfl
  rw [he, Category.id_comp]
  rfl

/-- The maps of the chosen limiting cones to the common parametrized slice. -/
def PullbackAlong.sourceEndpointLift {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    simplicialOvercategory p ⟶ ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram B.limits.cylinder) :=
  B.sourceComparison.liftCone ≫ productThinEndpoint B.limits.cylinder 0

/-- The map from the original target slice to the common parametrized slice. -/
def PullbackAlong.targetEndpointLift {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    simplicialOvercategory q ⟶ ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram B.limits.cylinder) :=
  B.targetComparison.liftCone ≫ productThinEndpoint B.limits.cylinder 1

theorem PullbackAlong.sourceEndpointLift_diagram {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.sourceEndpointLift ≫ B.limits.diagramSliceComparison = productSliceEndpoint (b := b) 0 b.h₀ := by
  rw [sourceEndpointLift, Category.assoc, B.limits.diagramSliceComparison_endpoint 0 b.h₀,
    ← Category.assoc, B.sourceComparison.section_spec, Category.id_comp]

theorem PullbackAlong.targetEndpointLift_diagram {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.targetEndpointLift ≫ B.limits.diagramSliceComparison = productSliceEndpoint (b := b) 1 b.h₁ := by
  rw [targetEndpointLift, Category.assoc, B.limits.diagramSliceComparison_endpoint 1 b.h₁,
    ← Category.assoc, B.targetComparison.section_spec, Category.id_comp]

private theorem restrict_toArrowSlice_eqToHom {K C : SSet.{u}} (i : (Δ[0] : SSet.{u}) ⟶ K)
    (p : K ⟶ C) {q : (Δ[0] : SSet.{u}) ⟶ C} (h : i ≫ p = q) :
    simplicialOvercategoryRestrict i h ≫ toArrowSlice q =
      simplicialOvercategoryRestrict i (p := p) rfl ≫ toArrowSlice (i ≫ p) ≫
        eqToHom (congrArg ArrowSlice h) := by
  subst q
  rw [eqToHom_refl, Category.comp_id]

private theorem LimitingCylinder.apexSliceComparison_toArrow {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) (j : Fin 2) :
    productThinEndpoint l.cylinder j ≫ l.apexSliceComparison ≫ (apexPointArrowIso l.apexEdge).hom ≫
      pullback.fst _ _ =
    simplicialOvercategoryRestrict (sJoinInl Δ[0] K)
        (p := intervalFace (sJoin Δ[0] K) j ≫ l.cylinder) rfl ≫
      toArrowSlice _ ≫ eqToHom (congrArg ArrowSlice (l.endpoint_apex j).symm) ≫ pullback.fst _ _ := by
  rw [← Category.assoc (productThinEndpoint l.cylinder j), l.apexSliceComparison_endpoint]
  simp only [Category.assoc, apexPointArrowIso_endpoint]
  rw [← Category.assoc (simplicialOvercategoryRestrict _ (l.endpoint_apex j).symm),
    restrict_toArrowSlice_eqToHom, Category.assoc, Category.assoc]

theorem PullbackAlong.sourceEndpointLift_apex {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.sourceEndpointLift ≫ B.limits.apexSliceComparison ≫ (apexPointArrowIso B.limits.apexEdge).hom ≫
      pullback.fst _ _ =
    B.sourceComparison.functor ≫ eqToHom (congrArg ArrowSlice (B.limits.endpoint_apex 0).symm) ≫
      pullback.fst _ _ := by
  rw [sourceEndpointLift, Category.assoc, B.limits.apexSliceComparison_toArrow]
  simp only [LimitSliceComparison.functor, Category.assoc]

theorem PullbackAlong.targetEndpointLift_apex {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.targetEndpointLift ≫ B.limits.apexSliceComparison ≫ (apexPointArrowIso B.limits.apexEdge).hom ≫
      pullback.fst _ _ =
    B.targetComparison.functor ≫ eqToHom (congrArg ArrowSlice (B.limits.endpoint_apex 1).symm) ≫
      pullback.fst _ _ := by
  rw [targetEndpointLift, Category.assoc, B.limits.apexSliceComparison_toArrow]
  simp only [LimitSliceComparison.functor, Category.assoc]

end LimitingEndpoints

end
end HigherToposTheory.DiagramSliceAdjunction
