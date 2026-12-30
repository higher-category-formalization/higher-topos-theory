module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceAttachedGraph
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceGraphSectionPairs
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.SliceInverseImages
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# Detection by the attached graph on mapping spaces

For HTT 7.1.6.15 the comparison of diagrams on the attached interval
provides compatible homotopies of both coordinates of a section pair.
Apply this to the restriction of the actual Cartesian family.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.SliceClassification LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_pairs_of_attached
    {X Z T : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) (U : X _⦋0⦌) :
    let k := SSet.yonedaEquiv.symm U
    let w := stdSimplex.δ.{u + 1} (0 : Fin 2)
    let D := pushout k w
    let l := pushout.inl k w
    let r := pushout.inr k w
    ∀ {f g : T ⟶ sectionPairs U Z} {A B : T ⟶ (ihom D).obj Z},
      A ≫ (pre l).app Z = f ≫ pullback.snd _ _ ≫ (inverseImageFunctors X Z).ι →
      A ≫ (pre r).app Z = f ≫ pullback.fst _ _ ≫ (pointedObjects Z).ι →
      B ≫ (pre l).app Z = g ≫ pullback.snd _ _ ≫ (inverseImageFunctors X Z).ι →
      B ≫ (pre r).app Z = g ≫ pullback.fst _ _ ≫ (pointedObjects Z).ι →
      AreHomotopic A B → AreHomotopic f g := by
  intro k w D l r f g A B hAl hAr hBl hBr h
  let : Z.Quasicategory := hZ.quasicategory
  let : ((ihom D).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨H, hH⟩ := h.exists_homotopy
  refine areHomotopic_sectionPairs hZ (H.h ≫ (pre l).app Z) (H.h ≫ (pre r).app Z)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← Category.assoc, H.h₀, hAl, Category.assoc]
  · rw [← Category.assoc, H.h₁, hBl, Category.assoc]
  · rw [← Category.assoc, H.h₀, hAr, Category.assoc]
  · rw [← Category.assoc, H.h₁, hBr, Category.assoc]
  · have hv : r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = l.app (op ⦋0⦌) U := by
      have h : k ≫ l = w ≫ r := pushout.condition
      have e := congrArg SSet.yonedaEquiv h
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, show SSet.yonedaEquiv k = U from
        Equiv.apply_symm_apply _ _, show SSet.yonedaEquiv w = stdSimplex.obj₀Equiv.symm 1 from by
          unfold w
          rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]] at e
      exact e.symm
    change (H.h ≫ (pre r).app Z) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Z = _
    rw [Category.assoc, Category.assoc, pre_evaluation, pre_evaluation, hv]
  · intro t a
    let F := (pre l).app Z ≫ evalAtVertex a Z
    have he : IsIso (homMk (homEdge H t)) := hH t
    refine ⟨_, _, (homEdge H t).map F, (mapHomotopyCategory F).map_isIso (homMk (homEdge H t)), ?_⟩
    refine (SSet.yonedaEquiv_symm_comp (homEdge H t).edge F).symm.trans ?_
    rw [homEdge_yoneda]
    simp only [F, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_sectionComparison_of_attached
    {X Y Z T : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {U : X _⦋0⦌} {p : X ⟶ Y} (hp : IsInverseImageFunctor p) {o : Y _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal Y o) :
    let k := SSet.yonedaEquiv.symm U
    let w := stdSimplex.δ.{u + 1} (0 : Fin 2)
    let D := pushout k w
    let l := pushout.inl k w
    let r := pushout.inr k w
    ∀ (N : D ⟶ Y) (F : T ⟶ (inverseImageFunctors Y Z : SSet.{u + 1}))
      (g : T ⟶ sectionPairs U Z) (B : T ⟶ (ihom D).obj Z),
      l ≫ N = p → r ≫ N = SSet.yonedaEquiv.symm α.edge →
      B ≫ (pre l).app Z = g ≫ pullback.snd _ _ ≫ (inverseImageFunctors X Z).ι →
      B ≫ (pre r).app Z = g ≫ pullback.fst _ _ ≫ (pointedObjects Z).ι →
      AreHomotopic (F ≫ (inverseImageFunctors Y Z).ι ≫ (pre N).app Z) B →
      AreHomotopic (F ≫ sectionComparison hp α ho Z) g := by
  intro k w D l r N F g B hl hr hL hR h
  have hpre {A B C : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) :
      (pre b).app Z ≫ (pre a).app Z = (pre (a ≫ b)).app Z := by
    rw [pre_map]
    rfl
  refine areHomotopic_pairs_of_attached hZ U ?_ ?_ hL hR h
  · rw [Category.assoc, Category.assoc, Category.assoc, sectionComparison_snd_assoc,
      inverseImageRestriction_ι, hpre, hl]
  · rw [Category.assoc, Category.assoc, Category.assoc, sectionComparison_fst_assoc,
      inverseImagePointedEvaluation_ι, hpre, hr]

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_sectionComparison_of_graph
    {X Y Z T : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {U : X _⦋0⦌} {p : X ⟶ Y} (hp : IsInverseImageFunctor p) {o : Y _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal Y o)
    {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) {x : Z _⦋0⦌}
    (g : T ⟶ cylinderMappingFiber x (φ.app _ U)) (d : T ⟶ sectionPairs U Z)
    (hd₀ : d ≫ pullback.fst _ _ ≫ (pointedObjects Z).ι = g ≫ pullback.fst _ _)
    (hd₁ : d ≫ pullback.snd _ _ = SSet.const (inverseImageVertex hφ)) :
    let k := SSet.yonedaEquiv.symm U
    let w := stdSimplex.δ.{u + 1} (0 : Fin 2)
    let D := pushout k w
    let l := pushout.inl k w
    let r := pushout.inr k w
    ∀ (N : D ⟶ Y) (F : T ⟶ (inverseImageFunctors Y Z : SSet.{u + 1}))
      (G : T ⊗ D ⟶ Z),
      l ≫ N = p → r ≫ N = SSet.yonedaEquiv.symm α.edge →
      (T ◁ l) ≫ G = snd T X ≫ φ → (T ◁ r) ≫ G = cylinderFamilyPrism g →
      AreHomotopic (F ≫ (inverseImageFunctors Y Z).ι ≫ (pre N).app Z)
        (curry ((β_ D T).hom ≫ G)) →
      AreHomotopic (F ≫ sectionComparison hp α ho Z) d := by
  intro k w D l r N F G hl hr hL hR h
  refine areHomotopic_sectionComparison_of_attached hZ hp α ho N F d _ hl hr ?_ ?_ h
  · rw [← Category.assoc d, hd₁, SSet.const_comp]
    change _ = SSet.const (X := T) (Y := (ihom X).obj Z) (inverseImageVertex hφ).val
    rw [inverseImageVertex_val]
    apply uncurry_injective
    have hc : (SSet.const (functionSpaceVertexEquiv X Z φ) : T ⟶ _) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ functionSpaceDiagramPoint φ := by
      change _ = SSet.const _ ≫ SSet.const _
      rw [SSet.comp_const]
    rw [hc, uncurry_functionSpaceDiagramPoint, uncurry_pre_app, uncurry_curry, ← Category.assoc,
      BraidedCategory.braiding_naturality_left, Category.assoc, hL, braiding_hom_snd_assoc]
  · rw [hd₀]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, BraidedCategory.braiding_naturality_left,
      Category.assoc, hR, cylinderFamilyPrism, cylinderMappingFiberHomEquiv_uncurry,
      ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the entire mapping space from K to L, the attached family at L
restricts to a diagram in the strict slice at K. Any family of inverse
images agreeing with this restriction on the canonical pair is a
categorical equivalence. -/
theorem exists_actualSliceAttachedMappingFiber (K L : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let r := lift a p
    let T := cylinderMappingFiber K L
    let m : T ⟶ E := pullback.fst _ _
    let F := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ C)
    let i : F ⟶ E := pullback.fst _ _
    let Q := fixedTargetArrowFiber (SSet.const L : (Δ[0] : SSet.{u + 1}) ⟶ C)
    let o : Q ⟶ E := pullback.fst _ _
    let k := SSet.yonedaEquiv.symm L
    let w : (Δ[0] : SSet.{u + 1}) ⟶ I := stdSimplex.δ 0
    let D := pushout k w
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (_hj : j ≫ a = 𝟙 C)
      (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (_hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre r).app E →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd I C) →
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = SliceClassification.swapFamily (𝟙 E) →
      ∀ (N : D ⟶ spaceSliceTopos L) (H : Q ⊗ D ⟶ E),
      pushout.inl k w ≫ N = (spaceSliceMorphism L).inverseImage →
      pushout.inr k w ≫ N = SSet.yonedaEquiv.symm (actualSliceCanonicalUnitEdge L).edge →
      H ≫ p = fst Q D ≫ o ≫ a →
      (Q ◁ pushout.inl k w) ≫ H = ((o ≫ a) ▷ C) ≫ SSet.ι₀ ≫ uncurry l →
      (Q ◁ pushout.inr k w) ≫ H = (o ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) →
      ∃ (b : T ⟶ Q) (G : T ⊗ D ⟶ F),
        b ≫ o = m ∧ b ≫ o ≫ a = SSet.const K ∧
        G ≫ i = (b ▷ D) ≫ H ∧
        ∀ f : T ⟶ (inverseImageFunctors (spaceSliceTopos L) F : SSet.{u + 1}),
          AreHomotopic (f ≫ (inverseImageFunctors (spaceSliceTopos L) F).ι ≫ (pre N).app F)
            (curry ((β_ D T).hom ≫ G)) →
          categoricalEquivalences f := by
  intro C I E p a r T m F i Q o k w D j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput N H hN hN' hH hL hR
  have hm : m ≫ r = SSet.const (K, L) := by
    change pullback.fst r (SSet.const (K, L)) ≫ r = _
    rw [pullback.condition, SSet.comp_const]
  have hma : m ≫ a = SSet.const K := by
    rw [← show r ≫ fst C C = a from lift_fst _ _, ← Category.assoc, hm, SSet.const_comp]
    rfl
  have hmp : m ≫ p = SSet.const L := by
    rw [← show r ≫ snd C C = p from lift_snd _ _, ← Category.assoc, hm, SSet.const_comp]
    rfl
  let b : T ⟶ Q := pullback.lift m (stdSimplex.isTerminalObj₀.from _) (by rw [hmp, SSet.comp_const])
  have hb : b ≫ o = m := pullback.lift_fst _ _ _
  have hba : b ≫ o ≫ a = SSet.const K := by rw [← Category.assoc, hb, hma]
  let G : T ⊗ D ⟶ F := pullback.lift ((b ▷ D) ≫ H) (stdSimplex.isTerminalObj₀.from _)
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, hba, SSet.comp_const, SSet.comp_const])
  have hG : G ≫ i = (b ▷ D) ≫ H := pullback.lift_fst _ _ _
  refine ⟨b, G, hb, hba, hG, ?_⟩
  intro f hf
  obtain ⟨hφ, x, g, d, _, hg, hd₀, hd₁, _, _, hTest⟩ :=
    exists_actualSliceFixedPair_sectionPair_equivalence K L j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput
  apply hTest f
  refine areHomotopic_sectionComparison_of_graph (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K)
    (.of_geometricMorphism (spaceSliceMorphism L)) (actualSliceCanonicalUnitEdge L)
    (isFinal_overcategoryVertex_id L) hφ g d hd₀ hd₁ N f G hN hN' ?_ ?_ hf
  · apply pullback.hom_ext
    · rw [Category.assoc, hG, ← Category.assoc, whisker_exchange, Category.assoc, hL,
        ← Category.assoc, ← comp_whiskerRight, hba]
      have he : ((SSet.const K : T ⟶ C) ▷ C) = snd T C ≫ lift (SSet.const K) (𝟙 C) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
        · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
      rw [he, Category.assoc, Category.assoc, Category.assoc, pullback.congrHom_hom,
        pullback.lift_fst, Category.comp_id, actualSliceCoefficientFiberFunctor_zero_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, hG, ← Category.assoc, whisker_exchange, Category.assoc, hR,
        ← Category.assoc, ← comp_whiskerRight, hb, hg]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end
end HigherToposTheory.ToposShape
