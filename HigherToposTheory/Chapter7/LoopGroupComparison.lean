module

public import HigherToposTheory.Chapter7.CechNerveSliceFaces
public import HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter6.CotensorLoopAction
import HigherToposTheory.Chapter6.SliceLiftsOverFinal
import HigherToposTheory.Chapter6.SlicePullbackProducts
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Foundations.PathTorsorComparison
import all HigherToposTheory.Chapter6.SliceLiftsOverFinal
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter7.CechNerveSliceFaces
import all HigherToposTheory.Chapter7.GroupObjectMultiplication

/-!
# The fundamental group and the Čech nerve of a point

Let `e : s ⟶ x` be a point of a quasicategory `C`, that is, `s` is final. There are two group
structures on the loop object of `x` at `e`. One is the fibre over `e` of the group object
`x ^ S¹ ⟶ x` of the slice, whose multiplication is that of the fundamental groups of the spaces
of morphisms to `x`. The other is given by the face maps of the Čech nerve of `e`.

- `IsCechNerveOf.hasFaceMultiplication_cotensorEvaluation`: the multiplication of the first group is
  given by the face maps of the Čech nerve.
- `IsCechNerveOf.exists_iso_cotensorEvaluation`: the two group objects of the homotopy category of
  `C` are isomorphic.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

/-- The action of a loop is an isomorphism. -/
private theorem isIso_sliceObjectLoop {x : C _⦋0⦌}
    {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (a : SimplicialHomotopyGroup (sliceObjectMaps d) 1 (sliceObjectPoint d)) :
    IsIso (sliceObjectLoop d a) :=
  ⟨sliceObjectLoop d a⁻¹, by rw [← sliceObjectLoop_mul, mul_inv_cancel, sliceObjectLoop_one],
    by rw [← sliceObjectLoop_mul, inv_mul_cancel, sliceObjectLoop_one]⟩

/-- Homotopic morphisms `s ⟶ x` with final source are isomorphic objects of the homotopy category of
the slice. -/
private theorem nonempty_iso_overcategoryVertex {s x : C _⦋0⦌} (hs : IsFinal C s) {f g : Edge s x}
    (h : homMk f = homMk g) : Nonempty (HomotopyCategory.mk (overcategoryVertex f) ≅
      HomotopyCategory.mk (overcategoryVertex g)) := by
  obtain ⟨ht⟩ := nonempty_isTerminal_of_isFinal hs
  have key {f g : Edge s x} (l : HomotopyCategory.mk (overcategoryVertex f) ⟶
      HomotopyCategory.mk (overcategoryVertex g)) (l' : HomotopyCategory.mk (overcategoryVertex g) ⟶
      HomotopyCategory.mk (overcategoryVertex f)) : IsIso (l ≫ l') := by
    have hf : (mapHomotopyCategory (simplicialOvercategoryProjection _)).obj
        (HomotopyCategory.mk (overcategoryVertex f)) = HomotopyCategory.mk s :=
      congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex f)
    obtain ⟨a, ha⟩ := exists_sliceObjectLoop_comp_eq (𝟙 _) (l ≫ l')
      ((ht.ofIso (eqToIso hf.symm)).hom_ext _ _)
    rw [ha, Category.comp_id]
    exact isIso_sliceObjectLoop a
  obtain ⟨l, -⟩ := exists_sliceSourceHom_eq (f := f) (g := g) (𝟙 _) (by rw [Category.id_comp, h])
  obtain ⟨l', -⟩ := exists_sliceSourceHom_eq (f := g) (g := f) (𝟙 _) (by rw [Category.id_comp, h])
  have h₁ := key l l'
  have h₂ := key l' l
  have : IsSplitMono l := ⟨⟨l' ≫ inv (l ≫ l'), by
    rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩
  have : IsSplitEpi l := ⟨⟨inv (l' ≫ l) ≫ l', by
    rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  have : IsIso l := isIso_of_mono_of_isSplitEpi l
  exact ⟨asIso l⟩

/-- **The fundamental group and the faces of the Čech nerve of a point.** Let `W` be a Čech nerve of
`e : s ⟶ x`, where `s` is final. There is an isomorphism of `W₁` with the pullback along `e` of the
group object `x ^ S¹ ⟶ x`, under which the multiplication is the face map `d₁`. Moreover every pair
of morphisms to `W₁` comes from a morphism to `W₂`, by `d₂` and `d₀`. -/
theorem IsCechNerveOf.hasFaceMultiplication_cotensorEvaluation
    [CartesianMonoidalCategory C.HomotopyCategory] (hC : IsCartesianFibration (arrowEndpoint C 1))
    {s x : C _⦋0⦌} (hs : IsFinal C s) {e : Edge s x} {W : AugmentedSimplicialObjectIn C}
    (hW : IsCechNerveOf W e)
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    [P.fibreFunctor.Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[2] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj (n := 0) hq hlim
    letI := P.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))
    HasFaceMultiplication (homotopySimplicialObject W.forget) (P.fibreFunctor.obj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))) ∧
    LiftsFacePairs (homotopySimplicialObject W.forget) := by
  have : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨V, rfl, hV⟩ : ∃ V : AugmentedSimplicialObjectIn (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)), V ≫ simplicialOvercategoryProjection _ = W ∧
        V.app (op ⦋0⦌) augmentedEmptyVertex = overcategoryVertex (Edge.id x) := by
    have hx : W.app (op ⦋0⦌) augmentedEmptyVertex = x := hW.augmentation
    clear * - hx
    subst hx
    exact W.exists_sliceLift
  obtain ⟨f, hf, hfe⟩ := V.exists_overcategoryVertex_sliceLift hV hW.2
  obtain ⟨j⟩ := nonempty_iso_overcategoryVertex hs hfe.symm
  obtain ⟨⟨l₁⟩, hU₂⟩ := hW.1.homotopyFaces_of_sliceLift hC
    (by rw [hV]; exact isFinal_overcategoryVertex_id x)
  let p := mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
  let S : SimplicialObject _ := V.homotopyFaces
  have hS₀ : S.obj (op ⦋0⦌) = HomotopyCategory.mk (overcategoryVertex f) :=
    congrArg HomotopyCategory.mk hf
  let j' : HomotopyCategory.mk (overcategoryVertex e) ≅ S.obj (op ⦋0⦌) := j ≪≫ eqToIso hS₀.symm
  obtain ⟨iS⟩ := nonempty_homotopyFaces_iso (V ≫ simplicialOvercategoryProjection _)
  let iS' : S ⋙ p ≅
      AugmentedSimplicialObjectIn.homotopyFaces (V ≫ simplicialOvercategoryProjection _) :=
    Functor.isoWhiskerLeft augIncl (Functor.isoWhiskerLeft (toHomotopyNerve _)
      (IntervalCorrespondence.mapHomotopyCategoryCompIso V _).symm)
  obtain ⟨D, κ, π, hπ, hD, ⟨m⟩⟩ := exists_endofunctor_products_of_slicePullback hC P
  obtain ⟨ρ, hρ_mul, hρ_one, hρ_map, hρ_comp, hρ_bij, hρ_eq⟩ := exists_cotensorLoopAction hq hlim
  let _ := sphereEvaluationGrpObj (n := 0) hq hlim
  let _ := P.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))
  have hV₀ : IsFinal C ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (V.app (op ⦋0⦌) (augmentedSimplexVertex 0))) := by
    rw [hf, simplicialOvercategoryProjection_overcategoryVertex]
    exact hs
  have hlift {d y} (o : d ⟶ S.obj (op ⦋0⦌)) (o' : y ⟶ S.obj (op ⦋0⦌)) (h : p.obj d ⟶ p.obj y) :
      ∃ h', p.map h' = h := by
    induction d with | _ d
    induction y with | _ y
    exact exists_map_projection_eq_of_isFinal hs (o ≫ j'.inv) (o' ≫ j'.inv) h
  have hsurj (T : C.HomotopyCategory) :
      ∃ d, Nonempty (d ⟶ S.obj (op ⦋0⦌)) ∧ Nonempty (p.obj d ≅ T) := by
    induction T with | _ t
    obtain ⟨g, ⟨o⟩⟩ := exists_overcategoryVertex_over_final hs e t
    exact ⟨_, ⟨o ≫ j'.hom⟩, ⟨eqToIso (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex g))⟩⟩
  obtain ⟨⟨i, hi⟩, hpairs⟩ := exists_iso_mul_faces_of_loop_action p (E := P.fibreFunctor)
    (v := S.obj (op ⦋0⦌)) D κ
    (fun w ↦ π w ≫ j'.hom) (fun g ↦ by rw [← Category.assoc, hπ])
    (fun w ↦ ⟨BinaryFan.isLimitCompLeftIso _ j'.hom (hD w).some⟩) m hsurj ρ hρ_mul hρ_one hρ_map
    hρ_comp (fun o ↦ hρ_bij hV₀ o) hρ_eq hlift l₁
    (d₀ := S.δ (0 : Fin 3)) (d₁ := S.δ (1 : Fin 3)) (d₂ := S.δ (2 : Fin 3))
    (S.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl).symm
    (S.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)
    (S.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) hU₂
  have h : HasFaceMultiplication (S ⋙ p) (P.fibreFunctor.obj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))) := ⟨i, hi⟩
  have h' : LiftsFacePairs (S ⋙ p) := fun T a b ↦ hpairs a b
  exact ⟨h.of_iso (iS' ≪≫ iS).symm, h'.of_iso (iS' ≪≫ iS).symm⟩

/-- **The fundamental group and the Čech nerve of a point.** Let `W` be a Čech nerve of `e : s ⟶ x`,
where `s` is final. Let `N` be a group object of the homotopy category with an isomorphism `W₁ ≅ N`
under which the multiplication is the face map `d₁`, where `W₂` is the product of two copies of `W₁`
by `d₀` and `d₂`. Then `N` is isomorphic to the pullback along `e` of the group object
`x ^ S¹ ⟶ x`. -/
theorem IsCechNerveOf.exists_iso_cotensorEvaluation
    [CartesianMonoidalCategory C.HomotopyCategory] (hC : IsCartesianFibration (arrowEndpoint C 1))
    {s x : C _⦋0⦌} (hs : IsFinal C s) {e : Edge s x} {W : AugmentedSimplicialObjectIn C}
    (hW : IsCechNerveOf W e)
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    [P.fibreFunctor.Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[2] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {N : C.HomotopyCategory} [GrpObj N]
    (hN : HasFaceMultiplication (homotopySimplicialObject W.forget) N) :
    letI := sphereEvaluationGrpObj (n := 0) hq hlim
    letI := P.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))
    ∃ i : P.fibreFunctor.obj
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))) ≅ N,
      IsMonHom i.hom := by
  let _ := sphereEvaluationGrpObj (n := 0) hq hlim
  let _ : GrpObj (P.fibreFunctor.obj
    (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1)))) :=
      P.fibreFunctor.grpObjObj
  obtain ⟨⟨i, hi⟩, hS⟩ := hW.hasFaceMultiplication_cotensorEvaluation hC hs P hq hlim
  obtain ⟨j, hj⟩ := hN
  exact ⟨i.symm ≪≫ j, isMonHom_of_mul_faces hS i j hi hj⟩

end

end HigherToposTheory
