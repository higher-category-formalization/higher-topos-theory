module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceGraphSection
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeSectionFibration
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeSectionFibration
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
import HigherToposTheory.Chapter3.MarkedLimits

/-!
# Marked graph sections in the certified slice classifier

Restrict the graph family to the strict slice of spaces over a fixed target.
The resulting map to the original certified classifier is Cartesian along
the source diagram at both endpoints of the graph cylinder. Evaluation at
either endpoint gives the corresponding actual slice family.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

private theorem uncurry_vertical {A X S : SSet.{v}} {p : X ⟶ S}
    (t : (Δ[1] : SSet.{v}) ⟶ (ihom A).obj X) (a : A ⟶ S)
    (h : t ≫ (ihom A).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a) :
    uncurry t ≫ p = fst A (Δ[1] : SSet.{v}) ≫ a := by
  rw [← uncurry_natural_right, h]
  have hc : stdSimplex.σ.{v} (0 : Fin 1) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hc, uncurry_functionSpaceDiagramPoint]

private theorem uliftLiftConst {A P I : SSet.{v}} (f : A ⟶ P) (k : I _⦋0⦌) :
    let U := SSet.uliftFunctor.{v + 1, v}
    let μ := Functor.Monoidal.μIso U P I
    lift (U.map f) (SSet.const (ULift.up k)) ≫ μ.hom = U.map (lift f (SSet.const k)) := by
  intro U μ
  have hμ₀ : μ.hom ≫ U.map (fst P I) = fst (U.obj P) (U.obj I) :=
    Functor.Monoidal.μ_fst U P I
  have hμ₁ : μ.hom ≫ U.map (snd P I) = snd (U.obj P) (U.obj I) :=
    Functor.Monoidal.μ_snd U P I
  have hν₀ : μ.inv ≫ fst (U.obj P) (U.obj I) = U.map (fst P I) := by
    rw [← hμ₀, Iso.inv_hom_id_assoc]
  have hν₁ : μ.inv ≫ snd (U.obj P) (U.obj I) = U.map (snd P I) := by
    rw [← hμ₁, Iso.inv_hom_id_assoc]
  apply (cancel_mono μ.inv).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, hν₀, ← Functor.map_comp]
    rw [hμ₀, lift_fst]
  · simp only [Category.assoc, lift_snd, hν₁, ← Functor.map_comp]
    rw [hμ₁, lift_snd]
    rfl

private theorem uliftLiftConst_id {P I : SSet.{v}} (k : I _⦋0⦌) :
    let U := SSet.uliftFunctor.{v + 1, v}
    lift (𝟙 (U.obj P)) (SSet.const (ULift.up k)) ≫ (Functor.Monoidal.μIso U P I).hom =
      U.map (lift (𝟙 P) (SSet.const k)) := by
  simpa only [CategoryTheory.Functor.map_id] using (uliftLiftConst (𝟙 P) k)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_graph_marked
    {C : SSet.{v}} {K : C _⦋0⦌} :
    let I := (Δ[1] : SSet.{v})
    let E := (ihom I).obj C
    let p := arrowEndpoint C 1
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{v}) ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    ∀ (t : I ⟶ (ihom E).obj E)
      (_h₀ : ∀ f : I ⟶ E, IsCartesianEdge p (f ≫ SSet.ι₀ ≫ uncurry t))
      (_h₁ : ∀ f : I ⟶ E, f ≫ p = SSet.const K → IsCartesianEdge p (f ≫ SSet.ι₁ ≫ uncurry t))
      (f : I ⟶ P) (k : I _⦋0⦌),
        IsCartesianEdge p (lift f (SSet.const k) ≫ (i ▷ I) ≫ uncurry t) := by
  intro I E p P i t h₀ h₁ f k
  obtain ⟨n, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  rw [← Category.assoc, lift_whiskerRight]
  fin_cases n
  · change IsCartesianEdge p (lift (f ≫ i) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ uncurry t)
    rw [show lift (f ≫ i) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        (f ≫ i) ≫ SSet.ι₀ from by rw [SSet.ι₀, CartesianMonoidalCategory.comp_lift,
          Category.comp_id, SSet.comp_const], Category.assoc]
    exact h₀ _
  · change IsCartesianEdge p (lift (f ≫ i) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ uncurry t)
    rw [show lift (f ≫ i) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
        (f ≫ i) ≫ SSet.ι₁ from by rw [SSet.ι₁, CartesianMonoidalCategory.comp_lift,
          Category.comp_id, SSet.comp_const], Category.assoc]
    apply h₁
    rw [Category.assoc]
    change f ≫ pullback.fst (arrowEndpoint C 1) (SSet.const K) ≫ arrowEndpoint C 1 = _
    rw [pullback.condition, SSet.comp_const, SSet.comp_const]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_markedFamilyOfActualSlice
    {C : SSet.{v}} {Y : MarkedSSet.{v + 1}}
    (q : Y.obj ⟶ SSet.uliftFunctor.{v + 1, v}.obj C) (hY : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ Y.obj,
      e ∈ Y.marked ↔ IsCartesianEdge q e) (K : C _⦋0⦌) :
    let I := (Δ[1] : SSet.{v})
    let E := (ihom I).obj C
    let p := arrowEndpoint C 1
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{v}) ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let a := arrowEndpoint C 0
    let U := SSet.uliftFunctor.{v + 1, v}
    let B := U.obj C
    ∀ (F : U.obj E ⟶ Y.obj) (_hF : F ≫ q = U.map p)
      (_hFC : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ U.obj E,
        IsCartesianEdge (U.map p) e → IsCartesianEdge q (e ≫ F))
      (D : SSet.{v}) (k : P ⊗ D ⟶ E) (_hk : k ≫ p = fst P D ≫ i ≫ a)
      (_hC : ∀ (f : I ⟶ P) (z : D _⦋0⦌), IsCartesianEdge p (lift f (SSet.const z) ≫ k)),
    let G := MarkedSSet.diagramParameter
      ((MarkedSSet.sharpOver B).obj (Over.mk (U.map (i ≫ a)))) (MarkedSSet.flat.obj (U.obj D))
    ∃ g : G ⟶ Over.mk ((Y.sharpHomEquiv B).symm q),
      g.left.hom = (Functor.Monoidal.μIso U P D).hom ≫ U.map k ≫ F := by
  intro I E p P i a U B F hF hFC D k hk hC G
  let μ := Functor.Monoidal.μIso U P D
  let δ := (uliftStdIso.{v, v + 1} ⦋1⦌).inv
  let m : G.left.obj ⟶ Y.obj := μ.hom ≫ U.map k ≫ F
  have hMark (e : (Δ[1] : SSet.{v + 1}) ⟶ G.left.obj) (he : e ∈ G.left.marked) :
      (e ≫ m) ∈ Y.marked := by
    change e ∈ (MarkedSSet.sharp.obj (U.obj P) ⊗ MarkedSSet.flat.obj (U.obj D)).marked at he
    obtain ⟨x, hx⟩ := (MarkedSSet.mem_flat_marked_iff _ _).1
      ((MarkedSSet.mem_tensorObj_marked_iff _ _ _).1 he).2
    obtain ⟨f, hf⟩ := fullyFaithfulSSetULift.map_surjective
      ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ e ≫ fst (U.obj P) (U.obj D))
    have hδ : δ ≫ U.map f = e ≫ fst (U.obj P) (U.obj D) := by
      rw [hf, Iso.inv_hom_id_assoc]
    let x₀ : D _⦋0⦌ := x.down
    have he' : e = lift (δ ≫ U.map f) (SSet.const (ULift.up x₀)) := by
      apply CartesianMonoidalCategory.hom_ext
      · change e ≫ fst (U.obj P) (U.obj D) = lift _ _ ≫ fst (U.obj P) (U.obj D)
        rw [lift_fst, hδ]
      · change e ≫ snd (U.obj P) (U.obj D) = lift _ _ ≫ snd (U.obj P) (U.obj D)
        rw [lift_snd]
        exact hx.symm
    have hμ : e ≫ μ.hom = δ ≫ U.map (lift f (SSet.const x₀)) := by
      rw [he', ← SSet.comp_const (f := δ), ← CartesianMonoidalCategory.comp_lift,
        Category.assoc, uliftLiftConst]
    apply (hY _).2
    change IsCartesianEdge q (e ≫ μ.hom ≫ U.map k ≫ F)
    rw [← Category.assoc e μ.hom, hμ, Category.assoc, ← Category.assoc (U.map (lift f (SSet.const x₀))),
      ← Functor.map_comp, ← Category.assoc δ]
    exact hFC _ (isCartesianEdge_uliftFunctor_map (hC f x₀))
  let g : G.left ⟶ Y := ⟨m, fun {_} he ↦ hMark _ he⟩
  have hg : g ≫ (Y.sharpHomEquiv B).symm q = G.hom := by
    apply MarkedSSet.hom_ext
    change (μ.hom ≫ U.map k ≫ F) ≫ q = fst (U.obj P) (U.obj D) ≫ U.map (i ≫ a)
    rw [Category.assoc, Category.assoc, hF, ← Functor.map_comp, hk, Functor.map_comp,
      ← Category.assoc μ.hom (U.map (fst P D))]
    rw [show μ.hom ≫ U.map (fst P D) = fst (U.obj P) (U.obj D) from Functor.Monoidal.μ_fst U P D]
  refine ⟨Over.homMk g hg, ?_⟩
  change m = _
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_markedGraphOfActualSlice
    {C : SSet.{v}} {Y : MarkedSSet.{v + 1}}
    (q : Y.obj ⟶ SSet.uliftFunctor.{v + 1, v}.obj C) (hY : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ Y.obj,
      e ∈ Y.marked ↔ IsCartesianEdge q e) (K : C _⦋0⦌) :
    let I := (Δ[1] : SSet.{v})
    let E := (ihom I).obj C
    let p := arrowEndpoint C 1
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{v}) ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let a := arrowEndpoint C 0
    let U := SSet.uliftFunctor.{v + 1, v}
    let B := U.obj C
    let μ := Functor.Monoidal.μIso U P I
    ∀ (F : U.obj E ⟶ Y.obj) (_hF : F ≫ q = U.map p)
      (_hFC : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ U.obj E,
        IsCartesianEdge (U.map p) e → IsCartesianEdge q (e ≫ F))
      (t : I ⟶ (ihom E).obj E)
      (_ht : t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a)
      (_h₀ : ∀ f : I ⟶ E, IsCartesianEdge p (f ≫ SSet.ι₀ ≫ uncurry t))
      (_h₁ : ∀ f : I ⟶ E, f ≫ p = SSet.const K → IsCartesianEdge p (f ≫ SSet.ι₁ ≫ uncurry t)),
    let G := MarkedSSet.diagramParameter
      ((MarkedSSet.sharpOver B).obj (Over.mk (U.map (i ≫ a)))) (MarkedSSet.flat.obj (U.obj I))
    ∃ g : G ⟶ Over.mk ((Y.sharpHomEquiv B).symm q),
      g.left.hom = μ.hom ≫ U.map ((i ▷ I) ≫ uncurry t) ≫ F := by
  intro I E p P i a U B μ F hF hFC t ht h₀ h₁ G
  let k : P ⊗ I ⟶ E := (i ▷ I) ≫ uncurry t
  have hk : k ≫ p = fst P I ≫ i ≫ a := by
    change (i ▷ I) ≫ uncurry t ≫ p = _
    rw [uncurry_vertical t a ht, whiskerRight_fst_assoc]
  exact exists_markedFamilyOfActualSlice q hY K F hF hFC I k hk (isCartesianEdge_graph_marked t h₀ h₁)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over the fixed-target strict slice, the actual graph has a marked lift
to the certified original classifier, with its underlying map prescribed
by the original graph and the comparison map of the classifier. -/
theorem exists_markedGraphOfCertifiedActualSlice
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let a := arrowEndpoint C 0
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let χ := actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι
    let Z := cartesianClassifierPullback χ
    let G := MarkedSSet.diagramParameter
      ((MarkedSSet.sharpOver B).obj (Over.mk (U.map (i ≫ a)))) (MarkedSSet.flat.obj (U.obj I))
    ∀ (t : I ⟶ (ihom E).obj E)
      (_ht : t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a)
      (_h₀ : ∀ f : I ⟶ E, IsCartesianEdge p (f ≫ SSet.ι₀ ≫ uncurry t))
      (_h₁ : ∀ f : I ⟶ E, f ≫ p = SSet.const K → IsCartesianEdge p (f ≫ SSet.ι₁ ≫ uncurry t)),
      ∃ (F : U.obj E ⟶ Z.left.obj) (g : G ⟶ Z),
        F ≫ Z.hom.hom = U.map p ∧
        (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ U.obj E,
          IsCartesianEdge (U.map p) e → IsCartesianEdge Z.hom.hom (e ≫ F)) ∧
        categoricalEquivalences F ∧
        g.left.hom = (Functor.Monoidal.μIso U P I).hom ≫ U.map ((i ▷ I) ≫ uncurry t) ≫ F ∧
        (∀ k : I _⦋0⦌, lift (𝟙 (U.obj P)) (SSet.const (ULift.up k)) ≫ g.left.hom =
          U.map (lift i (SSet.const k) ≫ uncurry t) ≫ F) := by
  intro C I E p P i a U B χ Z G t ht h₀ h₁
  let w := ambientUniversalProjection.{u + 1}.hom
  let classifier := oppositeOfClassifier (ψ ≫ LTop.{u}.ι)
  let Q := pullback.snd w classifier
  have hχ : χ ≫ catInfinity.oppositeIso.hom = classifier := by
    simp only [χ, actualSliceOppositeBase, oppositeOfClassifier, Functor.map_comp, Category.assoc, classifier]
  let e : Z.left.obj ≅ pullback w classifier :=
    oppositeClassifierForgetIso χ ≪≫ pullback.congrHom rfl hχ
  have hsnd : (pullback.congrHom (rfl : w = w) hχ).hom ≫ Q =
      pullback.snd w (χ ≫ catInfinity.oppositeIso.hom) := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, Category.comp_id]
  have hE : e.hom ≫ Q = Z.hom.hom := by
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc, hsnd, oppositeClassifierForgetIso_hom_snd]
  have hPull : IsPullback e.hom Z.hom.hom Q (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hE]⟩
  obtain ⟨hp, F, hF, hFC, hFE⟩ := hψ
  let A : U.obj E ⟶ Z.left.obj := F ≫ e.inv
  have hA : A ≫ Z.hom.hom = U.map p := by
    change (F ≫ e.inv) ≫ Z.hom.hom = _
    rw [Category.assoc, ← hE, Iso.inv_hom_id_assoc, hF]
  have hAC (f : (Δ[1] : SSet.{u + 2}) ⟶ U.obj E) (hf : IsCartesianEdge (U.map p) f) :
      IsCartesianEdge Z.hom.hom (f ≫ A) := by
    apply isCartesianEdge_of_isPullback hPull
    change IsCartesianEdge Q ((f ≫ F ≫ e.inv) ≫ e.hom)
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hFC _ hf
  have hMarked : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Z.left.obj,
      e ∈ Z.left.marked ↔ IsCartesianEdge Z.hom.hom e :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 (cartesianClassifierPullback_rlp χ)).2
  obtain ⟨g, hg⟩ := exists_markedGraphOfActualSlice Z.hom.hom hMarked K A hA hAC t ht h₀ h₁
  have hAE : categoricalEquivalences A := categoricalEquivalences.comp_mem _ _
    hFE.categoricalEquivalences (categoricalEquivalences.of_isIso e.inv)
  refine ⟨A, g, hA, hAC, hAE, hg, ?_⟩
  intro k
  have hμ : lift (𝟙 (U.obj P)) (SSet.const (ULift.up k)) ≫ (Functor.Monoidal.μIso U P I).hom =
      U.map (lift (𝟙 P) (SSet.const k)) := uliftLiftConst_id k
  have hstep : lift (𝟙 P) (SSet.const k) ≫ (i ▷ I) ≫ uncurry t =
      lift i (SSet.const k) ≫ uncurry t := by
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp]
  rw [hg]
  change lift (𝟙 (U.obj P)) (SSet.const (ULift.up k)) ≫
    (Functor.Monoidal.μIso U P I).hom ≫ U.map ((i ▷ I) ≫ uncurry t) ≫ A = _
  rw [← Category.assoc (lift _ _) (Functor.Monoidal.μIso U P I).hom, hμ, ← Functor.map_comp_assoc, hstep]

end
end HigherToposTheory.ToposShape
