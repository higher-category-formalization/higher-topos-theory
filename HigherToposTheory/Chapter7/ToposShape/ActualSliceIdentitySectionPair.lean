module

public import HigherToposTheory.Chapter6.LTopSlicePushouts
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceGraphSectionPairs
import HigherToposTheory.Chapter1.HomotopyGroupoids
import all HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter6.EtaleComposites
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.FunctorFamilies
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness

/-!
# Comparison of the complete section pair at the identity graph

Extend the canonical unit along the join-to-strict equivalence. Composing
with the counit of the actual Cartesian family produces a transformation
whose component at K identifies the graph with the canonical unit. The
result lies in the category of pairs, keeping the coefficient and the arrow
together.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.SliceClassification LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem exists_graphMate {A F C : SSet.{v}} [F.Quasicategory] [C.Quasicategory]
    (q : A ⟶ F) (m : F ⟶ C) (R φ : C ⟶ F) (hq : categoricalEquivalences q)
    (H : SSet.Homotopy (q ≫ 𝟙 F) (q ≫ m ≫ R))
    (ε : SSet.Homotopy (φ ≫ m) (𝟙 C)) :
    ∃ θ : SSet.Homotopy φ R, ∀ (x : A _⦋0⦌) (K : C _⦋0⦌)
      (hx : (q ≫ m).app (op ⦋0⦌) x = K)
      (d : Edge (q.app (op ⦋0⦌) x) (φ.app (op ⦋0⦌) K)),
      homMk (d.map m) ≫ homMk (homEdge ε K) = homMk ((Edge.id K).ofEq hx.symm rfl) →
      homMk d ≫ homMk (homEdge θ K) =
        homMk ((homEdge H x).ofEq rfl (congrArg (R.app (op ⦋0⦌)) hx)) := by
  let : ((ihom A).obj F).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom F).obj F).Quasicategory := functorSimplicialSet_quasicategory _ _
  have he := (SSet.categoricalEquivalences_iff_pre _).1 hq F
  let := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    he).isEquivalence_mapHomotopyCategory
  obtain ⟨ν, hν⟩ := exists_homotopy_of_full_precomposition q (F := 𝟙 F) (G := m ≫ R)
    (by infer_instance) H
  obtain ⟨θ, hθ⟩ := exists_homotopy_comp (homotopyPrecomp φ ν) (homotopyPostcomp R ε)
  refine ⟨θ, ?_⟩
  intro x K hx d hd
  subst K
  rw [← hθ, homEdge_homotopyPrecomp, homEdge_homotopyPostcomp]
  have hNat := homEdge_naturality ν d
  change homMk d ≫ homMk (homEdge ν _) = homMk (homEdge ν _) ≫
    homMk ((d.map m).map R) at hNat
  have hid : homMk ((d.map m).map R) ≫ homMk ((homEdge ε _).map R) = 𝟙 _ := by
    change _ = homMk (Edge.id ((q ≫ m).app (op ⦋0⦌) x)) at hd
    have h := congrArg (mapHomotopyCategory R).map hd
    rw [Functor.map_comp] at h
    rw [HomotopyCategory.homMk_id] at h
    exact h.trans ((mapHomotopyCategory R).map_id _)
  rw [← Category.assoc]
  refine (congrArg (· ≫ homMk ((homEdge ε _).map R)) hNat).trans ?_
  rw [Category.assoc, hid]
  exact (Category.comp_id _).trans (hν x)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualCoefficientCounit (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let k : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let m := pullback.fst p k ≫ a
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C)
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j)),
      let φ := actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom
      ∃ ε : SSet.Homotopy (φ ≫ m) (𝟙 C), ∀ L : C _⦋0⦌,
        SSet.yonedaEquiv.symm (homEdge ε L).edge =
          lift (SSet.const (K, L)) (𝟙 I) ≫ uncurry l ≫ a := by
  intro C I E p a k m j l hj hEnd hl φ
  let b : C ⟶ C ⊗ C := lift (SSet.const K) (𝟙 C)
  let c := (b ▷ I) ≫ uncurry l ≫ a
  have h₀ : SSet.ι₀ ≫ c = φ ≫ m := by
    unfold c φ m
    rw [SSet.ι₀_comp_assoc, Category.assoc, pullback.congrHom_hom, pullback.lift_fst_assoc,
      Category.comp_id, ← Category.assoc (actualSliceCoefficientFiberFunctor _ _ _ _ _),
      actualSliceCoefficientFiberFunctor_zero_fst, Category.assoc, Category.assoc]
  have h₁ : SSet.ι₁ ≫ c = 𝟙 C := by
    unfold c b
    rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, uncurry_endpoint _ _ hEnd, Category.assoc,
      hj, Category.comp_id, lift_snd]
  let ε := simplicialHomotopyOfCylinder c h₀ h₁
  refine ⟨ε, fun L ↦ ?_⟩
  rw [homEdge_yoneda]
  change lift (SSet.const L) (𝟙 I) ≫ (b ▷ I) ≫ uncurry l ≫ a = _
  have hb : (SSet.const L : I ⟶ C) ≫ b = SSet.const (K, L) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [b, SSet.comp_const] <;> rfl
  rw [← Category.assoc, lift_whiskerRight, hb]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceCanonicalMate (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let k : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let F := fixedTargetArrowFiber k
    let m := pullback.fst (targetEval C) k ≫ arrowEndpoint C 0
    let q := overcategoryToFixedTargetArrowFiber k
    let x := overcategoryVertex (Edge.id K)
    let R := (spaceSliceMorphism K).inverseImage ≫ q
    ∀ (φ : C ⟶ F) (ε : SSet.Homotopy (φ ≫ m) (𝟙 C))
      (d : Edge (q.app (op ⦋0⦌) x) (φ.app (op ⦋0⦌) K)),
      let hx : (q ≫ m).app (op ⦋0⦌) x = K := by
        rw [overcategoryToFixedTargetArrowFiber_source]
        exact simplicialOvercategoryProjection_overcategoryVertex _
      homMk (d.map m) ≫ homMk (homEdge ε K) = homMk ((Edge.id K).ofEq hx.symm rfl) →
      ∃ θ : SSet.Homotopy φ R, homMk d ≫ homMk (homEdge θ K) =
        homMk ((actualSliceCanonicalUnitEdge K).map q) := by
  intro C k F m q x R φ ε d hx hd
  let : F.Quasicategory := (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  let η := spaceSliceUnit K
  let H : SSet.Homotopy (q ≫ 𝟙 F) (q ≫ m ≫ R) :=
    simplicialHomotopyOfCylinder (η.h ≫ q)
      (by rw [← Category.assoc, η.h₀, Category.id_comp, Category.comp_id])
      (by rw [← Category.assoc, η.h₁, Category.assoc, ← Category.assoc q,
            overcategoryToFixedTargetArrowFiber_source])
  obtain ⟨θ, hθ⟩ := exists_graphMate q m R φ
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber k) H ε
  refine ⟨θ, (hθ x K hx d hd).trans ?_⟩
  apply congrArg homMk
  apply Edge.ext
  change (homEdge H x).edge = ((homEdge η x).map q).edge
  apply SSet.yonedaEquiv.symm.injective
  refine (homEdge_yoneda H x).trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp (homEdge η x).edge q))
  rw [homEdge_yoneda]
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderFunctorEdge_ends {A B : SSet.{v}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) :
    let I := (Δ[1] : SSet.{v})
    let T := (Δ[0] : SSet.{v})
    let w := snd T I ≫ SSet.yonedaEquiv.symm (HigherToposTheory.functorEdge H).edge
    SSet.ι₀ ≫ w = SSet.const (functionSpaceVertexEquiv _ _ f) ∧
      SSet.ι₁ ≫ w = SSet.const (functionSpaceVertexEquiv _ _ g) := by
  intro I T w
  let e := HigherToposTheory.functorEdge H
  constructor
  · change SSet.ι₀ ≫ snd T I ≫ SSet.yonedaEquiv.symm e.edge = _
    rw [SSet.ι₀, lift_snd_assoc, ← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  · change SSet.ι₁ ≫ snd T I ≫ SSet.yonedaEquiv.symm e.edge = _
    rw [SSet.ι₁, lift_snd_assoc, ← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem nonempty_iso_sectionPair_of_mate {F : SSet.{u + 1}}
    (hF : IsInfinityTopos.{u, u + 1} F)
    {φ R : spaces.{u} ⟶ F} (hφ : IsInverseImageFunctor φ) (hR : IsInverseImageFunctor R)
    (K : spaces.{u} _⦋0⦌) {x : F _⦋0⦌} (hx : IsFinal F x)
    (d : Edge x (φ.app _ K)) (d' : Edge x (R.app _ K))
    (θ : SSet.Homotopy φ R) (hθ : homMk d ≫ homMk (homEdge θ K) = homMk d') :
    Nonempty (HomotopyCategory.mk (sectionPair hF hφ d hx) ≅
      HomotopyCategory.mk (sectionPair hF hR d' hx)) := by
  let C := spaces.{u}
  let I := (Δ[1] : SSet.{u + 1})
  let T := (Δ[0] : SSet.{u + 1})
  let : F.Quasicategory := hF.quasicategory
  let P := sectionPairs K F
  let p := pullback.fst (pointedObjectsTarget F) (inverseImageEvaluation K F)
  let q := pullback.snd (pointedObjectsTarget F) (inverseImageEvaluation K F)
  let a := sectionPair hF hφ d hx
  let b := sectionPair hF hR d' hx
  let f : T ⟶ P := SSet.const a
  let g : T ⟶ P := SSet.const b
  obtain ⟨σ, hσ⟩ := exists_square_of_comp_eq d (Edge.id x) (homEdge θ K) d'
    (by rw [HomotopyCategory.homMk_id, Category.id_comp, hθ])
  let γ := simplicialHomotopyOfCylinder σ hσ.left.symm hσ.right.symm
  let W := snd T I ≫ SSet.yonedaEquiv.symm (HigherToposTheory.functorEdge θ).edge
  let V := snd T I ≫ SSet.yonedaEquiv.symm (HigherToposTheory.functorEdge γ).edge
  have wh := cylinderFunctorEdge_ends θ
  have vh := cylinderFunctorEdge_ends γ
  obtain ⟨w, hw, hw₀, hw₁⟩ := SliceClassification.exists_cylinder_lift (exists_inverseImageFunctors_eq C F)
    W (f ≫ q) (g ≫ q)
    (by rw [wh.1, show f = SSet.const a from rfl, SSet.const_comp, sectionPair_snd, SSet.const_comp]
        exact congrArg SSet.const (inverseImageVertex_val hφ).symm)
    (by rw [wh.2, show g = SSet.const b from rfl, SSet.const_comp, sectionPair_snd, SSet.const_comp]
        exact congrArg SSet.const (inverseImageVertex_val hR).symm)
  obtain ⟨z, hz, hz₀, hz₁⟩ := SliceClassification.exists_cylinder_lift ⟨_, pointedObjects_eq_fullSubcategory F⟩
    V (f ≫ p) (g ≫ p)
    (by rw [vh.1, show f = SSet.const a from rfl, SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const (sectionPair_fst hF hφ d hx).symm)
    (by rw [vh.2, show g = SSet.const b from rfl, SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const (sectionPair_fst hF hR d' hx).symm)
  have he : z ≫ pointedObjectsTarget F = w ≫ inverseImageEvaluation K F := by
    rw [pointedObjectsTarget, inverseImageEvaluation, ← Category.assoc, ← Category.assoc, hz, hw]
    unfold V W
    rw [Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg (snd T I ≫ ·) (congrArg SSet.yonedaEquiv.symm ?_)
    change ((HigherToposTheory.functorEdge γ).map (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) F)).edge =
      ((HigherToposTheory.functorEdge θ).map (evalAtVertex K F)).edge
    rw [HigherToposTheory.edge_map_evalAtVertex, HigherToposTheory.edge_map_evalAtVertex]
    apply SSet.yonedaEquiv.symm.injective
    exact (homEdge_yoneda γ _).trans hσ.bottom.symm
  let H : SSet.Homotopy f g := simplicialHomotopyOfCylinder (pullback.lift z w he)
    (by apply pullback.hom_ext <;>
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, hz₀, hw₀] <;> rfl)
    (by apply pullback.hom_ext <;>
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, hz₁, hw₁] <;> rfl)
  let e : Edge a b := (homEdge H (SSet.yonedaEquiv (𝟙 T))).ofEq
    (by rw [← SSet.yonedaEquiv_comp, Category.id_comp]; exact SSet.yonedaEquiv_const a)
    (by rw [← SSet.yonedaEquiv_comp, Category.id_comp]; exact SSet.yonedaEquiv_const b)
  let : P.Quasicategory := quasicategory_sectionPairs hF K
  let : (inverseImageFunctors C F : SSet.{u + 1}).KanComplex := hF.kanComplex_inverseImageFunctors_spaces
  let := homotopyCategory_isGroupoid_of_kanComplex (X := (inverseImageFunctors C F : SSet.{u + 1}))
  have hi : IsIso (homMk e) := isIso_homMk_of_isLeftFibration q
    (isLeftFibration_sectionPairs_snd hF K) e (by infer_instance)
  exact ⟨asIso (homMk e)⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The join-to-strict comparison is a map from the canonical section pair to
the graph at the literal identity. The coefficient in this pair is the full
functor obtained from the very same Cartesian family as the graph. -/
theorem exists_actualSliceIdentitySectionPair
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C) (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre (lift a p)).app E →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd I C) →
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = SliceClassification.swapFamily (𝟙 E) →
      let φ := actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom
      ∃ (hφ : IsInverseImageFunctor φ) (hx : IsFinal P x)
        (hq : IsInverseImageFunctor q) (d : Edge x (φ.app _ K)),
        SSet.yonedaEquiv.symm d.edge ≫ i =
          lift (SSet.const K ≫ curry (snd I C)) (𝟙 I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        IsMapOfSectionPairs (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K)
          (.of_geometricMorphism (spaceSliceMorphism K)) (actualSliceCanonicalUnitEdge K)
          (isFinal_overcategoryVertex_id K) hφ d hx hq := by
  intro C I A E p a P i q x j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput φ
  let k : A ⟶ C := SSet.const K
  let hP := isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K
  let : P.Quasicategory := hP.quasicategory
  let : (spaceSliceTopos K).Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  let : (fixedTargetArrowFiber (edgeEndpointPoint (actualSliceCoefficientBaseEdge j K) 0)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces
      (edgeVertex (actualSliceCoefficientBaseEdge j K) 0)).quasicategory
  have hφ : IsInverseImageFunctor φ :=
    (isInverseImageFunctor_actualSliceCoefficientFiberFunctor j l hj hJ hEnd hl hCL K).comp
      (HigherToposTheory.isInverseImageFunctor_of_categoricalEquivalences (categoricalEquivalences.of_isIso _))
  have hq : IsInverseImageFunctor q := HigherToposTheory.isInverseImageFunctor_of_categoricalEquivalences
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber k)
  have hx : IsFinal P x := hq.isFinal (isFinal_overcategoryVertex_id K)
  obtain ⟨d, ε, hd, hε, _, hComp⟩ :=
    exists_actualSliceIdentityGraph_counit K j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput
  obtain ⟨H, hH⟩ := exists_actualCoefficientCounit K j l hj hEnd hl
  have he : ε = homEdge H K := Edge.ext (SSet.yonedaEquiv.symm.injective (hε.trans (hH K).symm))
  rw [he] at hComp
  obtain ⟨θ, hθ⟩ := exists_actualSliceCanonicalMate K φ H d hComp
  have hi := nonempty_iso_sectionPair_of_mate hP hφ
    ((IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K)).comp hq)
    K hx d ((actualSliceCanonicalUnitEdge K).map q) θ hθ
  exact ⟨hφ, hx, hq, d, hd, ⟨hi.some.symm⟩⟩

end
end HigherToposTheory.ToposShape
