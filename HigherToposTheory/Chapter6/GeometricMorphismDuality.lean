module

public import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.ReconstructFamily
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.HigherMateGate

/-!
# Adjoint composition duality for geometric and algebraic morphisms

Composes coherent families of adjunctions (`AdjointFunctorCategories.Paired`)
and uses this to prove that the antiequivalence of HTT Remark 6.3.1.11
(`Fun^*(M, Y) ≃ Fun_*(Y, M)ᵒᵖ`) intertwines `algebraicPrecomposition` with
`geometricPostcomposition` up to homotopy. Consequently, for any paired family
`e : K ⟶ Fun_*(M, X)` and `eL : Kᵒᵖ ⟶ Fun^*(X, M)`, the universal property `(*)`
of [HTT Proposition 6.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=632)
in pushforward orientation is equivalent to the algebraic precomposition criterion
in inverse-image orientation.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Ho" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight Ho

/-! ### Homotopy invariance of categorical equivalences -/

/-- Categorical equivalences between quasicategories are invariant under homotopy. -/
theorem categoricalEquivalences_iff_of_areHomotopic {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences g := by
  obtain ⟨I, H, h₀, h₁⟩ := (areHomotopic_iff_areLeftHomotopic f g).1 h
  have hi₀ : SSet.categoricalEquivalences I.i₀ :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      I.isCategoricalEquivalence_i₀
  have hi₁ : SSet.categoricalEquivalences I.i₁ :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      I.isCategoricalEquivalence_i₁
  constructor
  · intro hf
    have hH : SSet.categoricalEquivalences H :=
      SSet.categoricalEquivalences.of_precomp I.i₀ H hi₀ (h₀.symm ▸ hf)
    rw [← h₁]
    exact SSet.categoricalEquivalences.comp_mem _ _ hi₁ hH
  · intro hg
    have hH : SSet.categoricalEquivalences H :=
      SSet.categoricalEquivalences.of_precomp I.i₁ H hi₁ (h₁.symm ▸ hg)
    rw [← h₀]
    exact SSet.categoricalEquivalences.comp_mem _ _ hi₀ hH

/-! ### Extracting paired algebraic/geometric families via trivial Kan lifting -/

/-- Any family of geometric morphisms `e : K ⟶ Fun_*(M, X)` lifts against the trivial
Kan fibration `rightEndpoint X M : Paired X M ⟶ Fun^R(M, X)ᵒᵖ` to a coherent paired
adjunction family `p : Kᵒᵖ ⟶ Paired X M` and a paired algebraic family
`eL : Kᵒᵖ ⟶ Fun^*(X, M)`. -/
theorem exists_paired_of_geometric {K M X : SSet.{u}} [M.Quasicategory] [X.Quasicategory]
    (e : K ⟶ (geometricMorphisms M X : SSet.{u})) :
    ∃ (eL : K.op ⟶ (algebraicMorphisms X M : SSet.{u}))
      (p : K.op ⟶ Paired X M),
      p ≫ leftEndpoint X M = eL ≫ algebraicToFunLeft X M ∧
      p ≫ rightEndpoint X M = SSet.opFunctor.map (e ≫ geometricToFunRight M X) := by
  let : (functorSimplicialSet X M).Quasicategory := functorSimplicialSet_quasicategory X M
  let : (functorSimplicialSet M X).Quasicategory := functorSimplicialSet_quasicategory M X
  let bot := (⊥ : K.op.Subcomplex).ι
  have hbot : Mono bot := inferInstance
  let r : K.op ⟶ (FunRight M X : SSet.{u}).op :=
    SSet.opFunctor.map (e ≫ geometricToFunRight M X)
  have sq : CommSq (Subcomplex.isInitialBot.to (Paired X M)) bot (rightEndpoint X M) r :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨l⟩ := (TwistedAttachment.endpointFibrations.2 bot hbot).sq_hasLift sq |>.exists_lift
  let p : K.op ⟶ Paired X M := l.l
  have hpR : p ≫ rightEndpoint X M = r := l.fac_right
  have hRange : Subcomplex.range (p ≫ leftEndpoint X M ≫ (FunLeft X M).ι) ≤
      algebraicMorphisms X M := by
    apply range_le_fullSubcategory_of_vertices
    intro k
    let q : (Paired X M) _⦋0⦌ := p.app (op ⦋0⦌) k
    have hadj := Families.adjoint_at q.property (𝟙 (Δ[0] : SSet.{u}))
    have hql : q.val.left = SSet.yonedaEquiv.symm ((p ≫ leftEndpoint X M).app (op ⦋0⦌) k) := by
      rw [← leftEndpoint_app_yoneda q]; rfl
    have hqr : q.val.right = SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) k) := by
      rw [← rightEndpoint_app_yoneda q]
      have hpr : (rightEndpoint X M).app (op ⦋0⦌) q = r.app (op ⦋0⦌) k := by
        change (p ≫ rightEndpoint X M).app (op ⦋0⦌) k = r.app (op ⦋0⦌) k
        rw [hpR]
      rw [hpr]
    have hleft : leftAt q.val.left (𝟙 (Δ[0] : SSet.{u})) =
        functorSimplicialSetVertexEquiv X M ((p ≫ leftEndpoint X M).app (op ⦋0⦌) k).val := by
      change δ₀ X ≫ leftFamily q.val.left = _
      rw [leftFamily, ← vert_decode, hql, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hright : rightAt q.val.right (𝟙 (Δ[0] : SSet.{u})) =
        geometricVertexFunctor (e.app (op ⦋0⦌) (SSet.opObjEquiv k)) := by
      let τ : (Δ[0] : SSet.{u}).op ⟶ functorSimplicialSet M X :=
        SSet.opFunctor.map q.val.right ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (FunRight M X).ι
      have hr : rightAt q.val.right (𝟙 (Δ[0] : SSet.{u})) = δ₀ M ≫ uncurry (opPoint ≫ τ) := by
        unfold rightAt
        rw [SSet.opFunctor.map_id, Category.comp_id, rightFamily, uncurry_natural_left,
          ← Category.assoc]
        have hat : atPoint M opPoint.{u} = δ₀ M ≫ (M ◁ opPoint.{u}) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [δ₀, atPoint_fst]
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
            have h1 : atPoint M opPoint.{u} ≫ snd M (Δ[0] : SSet.{u}).op =
                stdSimplex.isTerminalObj₀.from M ≫ opPoint.{u} :=
              CartesianMonoidalCategory.lift_snd _ _
            have h2 : δ₀ M ≫ snd M Pt = stdSimplex.isTerminalObj₀.from M :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [h1, ← Category.assoc, h2]
        rw [hat, Category.assoc, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left]
        rfl
      rw [hr, ← vert_decode (opPoint ≫ τ)]
      congr 1
      have hp0 : SSet.opObjEquiv (SSet.yonedaEquiv opPoint.{u}) =
          SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
        apply SSet.yonedaEquiv.symm.injective
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have h1 : SSet.yonedaEquiv (opPoint ≫ τ) =
          (SSet.opObjEquiv (SSet.yonedaEquiv q.val.right)).val := by
        change (SSet.opObjEquiv (q.val.right.app (op ⦋0⦌)
          (SSet.opObjEquiv (SSet.yonedaEquiv opPoint)))).val = _
        rw [hp0]
        rfl
      rw [h1, hqr, Equiv.apply_symm_apply]
      change (e ≫ geometricToFunRight M X ≫ (FunRight M X).ι).app (op ⦋0⦌) (SSet.opObjEquiv k) = _
      rw [geometricToFunRight_ι]
      rfl
    rw [hleft, hright] at hadj
    obtain ⟨f', hadj', hlex'⟩ :=
      isGeometricPushforward_geometricVertexFunctor (e.app (op ⦋0⦌) (SSet.opObjEquiv k))
    have hHom : AreHomotopic f'
        (functorSimplicialSetVertexEquiv X M ((p ≫ leftEndpoint X M).app (op ⦋0⦌) k).val) :=
      hadj'.areHomotopic_leftAdjoint_of_universe hadj
    change IsAlgebraicMorphismMap
      (functorSimplicialSetVertexEquiv X M ((p ≫ leftEndpoint X M).app (op ⦋0⦌) k).val)
    exact ⟨⟨_, hadj⟩, hlex'.of_homotopic hHom⟩
  let eL : K.op ⟶ (algebraicMorphisms X M : SSet.{u}) :=
    Subcomplex.lift (p ≫ leftEndpoint X M ≫ (FunLeft X M).ι) hRange
  refine ⟨eL, p, ?_, hpR⟩
  apply (cancel_mono (FunLeft X M).ι).1
  rw [Category.assoc, Category.assoc, algebraicToFunLeft_ι, Subcomplex.lift_ι]

/-- Any family of algebraic morphisms `eL : Kᵒᵖ ⟶ Fun^*(X, M)` lifts against the trivial
Kan fibration `leftEndpoint X M : Paired X M ⟶ Fun^L(X, M)` to a coherent paired
adjunction family `p : Kᵒᵖ ⟶ Paired X M` and a paired geometric family
`e : K ⟶ Fun_*(M, X)`. -/
theorem exists_paired_of_algebraic {K X M : SSet.{u}} [X.Quasicategory] [M.Quasicategory]
    (eL : K.op ⟶ (algebraicMorphisms X M : SSet.{u})) :
    ∃ (e : K ⟶ (geometricMorphisms M X : SSet.{u}))
      (p : K.op ⟶ Paired X M),
      p ≫ leftEndpoint X M = eL ≫ algebraicToFunLeft X M ∧
      p ≫ rightEndpoint X M = SSet.opFunctor.map (e ≫ geometricToFunRight M X) := by
  let bot := (⊥ : K.op.Subcomplex).ι
  have hbot : Mono bot := inferInstance
  have sq : CommSq (Subcomplex.isInitialBot.to (Paired X M)) bot (leftEndpoint X M)
      (eL ≫ algebraicToFunLeft X M) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨l⟩ := (TwistedAttachment.endpointFibrations.1 bot hbot).sq_hasLift sq |>.exists_lift
  let p : K.op ⟶ Paired X M := l.l
  have hpL : p ≫ leftEndpoint X M = eL ≫ algebraicToFunLeft X M := l.fac_right
  let rOp : K ⟶ functorSimplicialSet M X :=
    (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
      SSet.opFunctor.map (p ≫ rightEndpoint X M) ≫
      (SSet.opFunctorCompOpFunctorIso.app (FunRight M X : SSet.{u})).hom ≫
      (FunRight M X).ι
  have hRange : Subcomplex.range rOp ≤ geometricMorphisms M X := by
    apply range_le_fullSubcategory_of_vertices
    intro k
    let k' : K.op _⦋0⦌ := SSet.opObjEquiv.symm k
    let q : (Paired X M) _⦋0⦌ := p.app (op ⦋0⦌) k'
    have hadj := Families.adjoint_at q.property (𝟙 (Δ[0] : SSet.{u}))
    have hql : q.val.left = SSet.yonedaEquiv.symm ((eL ≫ algebraicToFunLeft X M).app (op ⦋0⦌) k') := by
      rw [← leftEndpoint_app_yoneda q]
      have hl : (leftEndpoint X M).app (op ⦋0⦌) q = (eL ≫ algebraicToFunLeft X M).app (op ⦋0⦌) k' := by
        change (p ≫ leftEndpoint X M).app (op ⦋0⦌) k' = _
        rw [hpL]
      rw [hl]
    have hqr : q.val.right = SSet.yonedaEquiv.symm ((p ≫ rightEndpoint X M).app (op ⦋0⦌) k') := by
      rw [← rightEndpoint_app_yoneda q]; rfl
    have hleft : leftAt q.val.left (𝟙 (Δ[0] : SSet.{u})) =
        algebraicVertexFunctor (eL.app (op ⦋0⦌) k') := by
      change δ₀ X ≫ leftFamily q.val.left = _
      rw [leftFamily, ← vert_decode, hql, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change functorSimplicialSetVertexEquiv X M
        ((eL ≫ algebraicToFunLeft X M ≫ (FunLeft X M).ι).app (op ⦋0⦌) k') = _
      rw [algebraicToFunLeft_ι]
      rfl
    have hright : rightAt q.val.right (𝟙 (Δ[0] : SSet.{u})) =
        functorSimplicialSetVertexEquiv M X (rOp.app (op ⦋0⦌) k) := by
      let τ : (Δ[0] : SSet.{u}).op ⟶ functorSimplicialSet M X :=
        SSet.opFunctor.map q.val.right ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (FunRight M X).ι
      have hr : rightAt q.val.right (𝟙 (Δ[0] : SSet.{u})) = δ₀ M ≫ uncurry (opPoint ≫ τ) := by
        unfold rightAt
        rw [SSet.opFunctor.map_id, Category.comp_id, rightFamily, uncurry_natural_left,
          ← Category.assoc]
        have hat : atPoint M opPoint.{u} = δ₀ M ≫ (M ◁ opPoint.{u}) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [δ₀, atPoint_fst]
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
            have h1 : atPoint M opPoint.{u} ≫ snd M (Δ[0] : SSet.{u}).op =
                stdSimplex.isTerminalObj₀.from M ≫ opPoint.{u} :=
              CartesianMonoidalCategory.lift_snd _ _
            have h2 : δ₀ M ≫ snd M Pt = stdSimplex.isTerminalObj₀.from M :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [h1, ← Category.assoc, h2]
        rw [hat, Category.assoc, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left]
        rfl
      rw [hr, ← vert_decode (opPoint ≫ τ)]
      congr 1
      have hp0 : SSet.opObjEquiv (SSet.yonedaEquiv opPoint.{u}) =
          SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
        apply SSet.yonedaEquiv.symm.injective
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have h1 : SSet.yonedaEquiv (opPoint ≫ τ) =
          (SSet.opObjEquiv (SSet.yonedaEquiv q.val.right)).val := by
        change (SSet.opObjEquiv (q.val.right.app (op ⦋0⦌)
          (SSet.opObjEquiv (SSet.yonedaEquiv opPoint)))).val = _
        rw [hp0]
        rfl
      rw [h1, hqr, Equiv.apply_symm_apply]
      rfl
    rw [hleft, hright] at hadj
    change IsGeometricPushforward (functorSimplicialSetVertexEquiv M X (rOp.app (op ⦋0⦌) k))
    exact ⟨algebraicVertexFunctor (eL.app (op ⦋0⦌) k'), hadj,
      (isAlgebraicMorphismMap_algebraicVertexFunctor (eL.app (op ⦋0⦌) k')).2⟩
  let e : K ⟶ (geometricMorphisms M X : SSet.{u}) := Subcomplex.lift rOp hRange
  refine ⟨e, p, hpL, ?_⟩
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have : Mono (SSet.opFunctor.map (FunRight M X).ι) := Functor.map_mono SSet.opFunctor _
  apply (cancel_mono (SSet.opFunctor.map (FunRight M X).ι)).1
  rw [Category.assoc, ← SSet.opFunctor.map_comp, Category.assoc, geometricToFunRight_ι,
    Subcomplex.lift_ι]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-! ### Composition of coherent paired adjunction families -/

private theorem two_maps_same_leftEndpoint_homotopic {Z X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory]
    {q₁ q₂ : Z ⟶ Paired X Y} (h : q₁ ≫ leftEndpoint X Y = q₂ ≫ leftEndpoint X Y) :
    AreHomotopic (q₁ ≫ rightEndpoint X Y) (q₂ ≫ rightEndpoint X Y) := by
  let : (FunRight Y X : SSet.{u}).op.Quasicategory := rightQuasicategory
  let J := SSet.coherentIso.{u}
  let i : Z ⨿ Z ⟶ Z ⊗ J :=
    coprod.desc (lift (𝟙 Z) (SSet.const SSet.coherentIso.x₀))
      (lift (𝟙 Z) (SSet.const SSet.coherentIso.x₁))
  have hi : Mono i := mono_coprod_desc_const_endpoints Z J coherentIso_x₀_ne_x₁
  have hsq : CommSq (coprod.desc q₁ q₂) i (leftEndpoint X Y)
      (fst Z J ≫ q₁ ≫ leftEndpoint X Y) := by
    refine ⟨?_⟩
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, CartesianMonoidalCategory.lift_fst_assoc,
        Category.id_comp]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, CartesianMonoidalCategory.lift_fst_assoc,
        Category.id_comp, h]
  obtain ⟨L⟩ := (TwistedAttachment.endpointFibrations.1 i hi).sq_hasLift hsq |>.exists_lift
  let : J.KanComplex := coherentIso_kanComplex
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
    ⟨L.l ≫ rightEndpoint X Y, ?_, ?_⟩
  · have hl := congrArg (coprod.inl ≫ ·) L.fac_left
    simp only [i, coprod.inl_desc_assoc, coprod.inl_desc] at hl
    rw [← Category.assoc, hl]
  · have hr := congrArg (coprod.inr ≫ ·) L.fac_left
    simp only [i, coprod.inr_desc_assoc, coprod.inr_desc] at hr
    rw [← Category.assoc, hr]

/-- Opposite product isomorphism `(A ⊗ B)ᵒᵖ ≅ Aᵒᵖ ⊗ Bᵒᵖ`. -/
@[expose] def opTensorIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op where
  hom := lift (SSet.opFunctor.map (fst A B)) (SSet.opFunctor.map (snd A B))
  inv :=
    { app d := ↾fun p ↦ SSet.opObjEquiv.symm (SSet.opObjEquiv p.1, SSet.opObjEquiv p.2)
      naturality _ _ _ := rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Composing two coherent paired adjunction families `p₁ : K₁ ⟶ Paired X M` and
`p₂ : K₂ ⟶ Paired M Y` produces a coherent paired adjunction family
`K₁ ⊗ K₂ ⟶ Paired X Y` whose left endpoint is left-to-right composition and whose
right endpoint is right-to-left composition. -/
theorem exists_composePaired {K₁ K₂ X M Y : SSet.{u}}
    [X.Quasicategory] [M.Quasicategory] [Y.Quasicategory]
    (p₁ : K₁ ⟶ Paired X M) (p₂ : K₂ ⟶ Paired M Y) :
    ∃ q : K₁ ⊗ K₂ ⟶ Paired X Y,
      q ≫ leftEndpoint X Y ≫ (FunLeft X Y).ι =
        lift (fst K₁ K₂ ≫ p₁ ≫ leftEndpoint X M ≫ (FunLeft X M).ι)
          (snd K₁ K₂ ≫ p₂ ≫ leftEndpoint M Y ≫ (FunLeft M Y).ι) ≫ internalComp X M Y ∧
      SSet.opFunctor.map (q ≫ rightEndpoint X Y) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫ (FunRight Y X).ι =
        (opTensorIso K₁ K₂).hom ≫
        lift
          (snd K₁.op K₂.op ≫ SSet.opFunctor.map (p₂ ≫ rightEndpoint M Y) ≫
            (SSet.opFunctorCompOpFunctorIso.app (FunRight Y M : SSet.{u})).hom ≫ (FunRight Y M).ι)
          (fst K₁.op K₂.op ≫ SSet.opFunctor.map (p₁ ≫ rightEndpoint X M) ≫
            (SSet.opFunctorCompOpFunctorIso.app (FunRight M X : SSet.{u})).hom ≫ (FunRight M X).ι) ≫
        internalComp Y M X := by
  let Z := K₁ ⊗ K₂
  let f₁ := familyOfPairedMap p₁
  let f₂ := familyOfPairedMap p₂
  have hf₁ : f₁.IsPointwiseUnit := familyOfPairedMap_isPointwiseUnit p₁
  have hf₂ : f₂.IsPointwiseUnit := familyOfPairedMap_isPointwiseUnit p₂
  have hf₁L : f₁.left = p₁ ≫ leftEndpoint X M := rfl
  have hf₁R : f₁.right = p₁ ≫ rightEndpoint X M := rfl
  have hf₂L : f₂.left = p₂ ≫ leftEndpoint M Y := rfl
  have hf₂R : f₂.right = p₂ ≫ rightEndpoint M Y := rfl
  let rawL : Z ⟶ functorSimplicialSet X Y :=
    lift (fst K₁ K₂ ≫ f₁.left ≫ (FunLeft X M).ι)
      (snd K₁ K₂ ≫ f₂.left ≫ (FunLeft M Y).ι) ≫ internalComp X M Y
  have hRangeL : Subcomplex.range rawL ≤ FunLeft X Y := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨k₁, k₂⟩
    have hraw : rawL.app (op ⦋0⦌) (k₁, k₂) =
        (internalComp X M Y).app (op ⦋0⦌)
          ((f₁.left.app (op ⦋0⦌) k₁).val, (f₂.left.app (op ⦋0⦌) k₂).val) := by
      let pk := lift (SSet.yonedaEquiv.symm k₁) (SSet.yonedaEquiv.symm k₂)
      have hpk : SSet.yonedaEquiv pk = (k₁, k₂) := yonedaEquiv_lift_symm k₁ k₂
      rw [← hpk, ← SSet.yonedaEquiv_comp]
      have hl : pk ≫ lift (fst K₁ K₂ ≫ f₁.left ≫ (FunLeft X M).ι)
          (snd K₁ K₂ ≫ f₂.left ≫ (FunLeft M Y).ι) =
          lift (SSet.yonedaEquiv.symm (f₁.left.app (op ⦋0⦌) k₁).val)
            (SSet.yonedaEquiv.symm (f₂.left.app (op ⦋0⦌) k₂).val) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
      rw [← Category.assoc, hl, SSet.yonedaEquiv_comp, yonedaEquiv_lift_symm]
    change ∃ g : Y ⟶ X, IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv X Y (rawL.app (op ⦋0⦌) (k₁, k₂))) g
    rw [hraw, internalComp_vertex]
    obtain ⟨g₁, hg₁⟩ := (mem_fullSubcategory_obj_zero _ _).1 (f₁.left.app (op ⦋0⦌) k₁).property
    obtain ⟨g₂, hg₂⟩ := (mem_fullSubcategory_obj_zero _ _).1 (f₂.left.app (op ⦋0⦌) k₂).property
    exact ⟨g₂ ≫ g₁, isQuasicategoryLeftAdjoint_comp _ _ _ _ hg₁ hg₂⟩
  let leftMap : Z ⟶ (FunLeft X Y : SSet.{u}) := Subcomplex.lift rawL hRangeL
  let r₁Op : K₁.op ⟶ functorSimplicialSet M X :=
    SSet.opFunctor.map f₁.right ≫
      (SSet.opFunctorCompOpFunctorIso.app (FunRight M X : SSet.{u})).hom ≫ (FunRight M X).ι
  let r₂Op : K₂.op ⟶ functorSimplicialSet Y M :=
    SSet.opFunctor.map f₂.right ≫
      (SSet.opFunctorCompOpFunctorIso.app (FunRight Y M : SSet.{u})).hom ≫ (FunRight Y M).ι
  let rawR : Z.op ⟶ functorSimplicialSet Y X :=
    (opTensorIso K₁ K₂).hom ≫ lift (snd K₁.op K₂.op ≫ r₂Op) (fst K₁.op K₂.op ≫ r₁Op) ≫
      internalComp Y M X
  have hRangeR : Subcomplex.range rawR ≤ FunRight Y X := by
    apply range_le_fullSubcategory_of_vertices
    intro z
    let k₁ : K₁.op _⦋0⦌ := (SSet.opFunctor.map (fst K₁ K₂)).app (op ⦋0⦌) z
    let k₂ : K₂.op _⦋0⦌ := (SSet.opFunctor.map (snd K₁ K₂)).app (op ⦋0⦌) z
    have hraw : rawR.app (op ⦋0⦌) z =
        (internalComp Y M X).app (op ⦋0⦌) (r₂Op.app (op ⦋0⦌) k₂, r₁Op.app (op ⦋0⦌) k₁) := by
      have hz : SSet.yonedaEquiv.symm z ≫ (opTensorIso K₁ K₂).hom =
          lift (SSet.yonedaEquiv.symm k₁) (SSet.yonedaEquiv.symm k₂) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, opTensorIso, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · rw [Category.assoc, opTensorIso, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_snd]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h0 : rawR.app (op ⦋0⦌) z = SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ rawR) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h0]
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ (opTensorIso K₁ K₂).hom ≫
        lift (snd K₁.op K₂.op ≫ r₂Op) (fst K₁.op K₂.op ≫ r₁Op) ≫ internalComp Y M X) = _
      rw [← Category.assoc, hz]
      have hl : lift (SSet.yonedaEquiv.symm k₁) (SSet.yonedaEquiv.symm k₂) ≫
          lift (snd K₁.op K₂.op ≫ r₂Op) (fst K₁.op K₂.op ≫ r₁Op) =
          lift (SSet.yonedaEquiv.symm (r₂Op.app (op ⦋0⦌) k₂))
            (SSet.yonedaEquiv.symm (r₁Op.app (op ⦋0⦌) k₁)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [← Category.assoc, hl, SSet.yonedaEquiv_comp, yonedaEquiv_lift_symm]
    change ∃ f : X ⟶ Y, IsQuasicategoryLeftAdjoint f
      (functorSimplicialSetVertexEquiv Y X (rawR.app (op ⦋0⦌) z))
    rw [hraw, internalComp_vertex]
    have hm1 : r₁Op.app (op ⦋0⦌) k₁ ∈ (FunRight M X).obj (op ⦋0⦌) :=
      ((SSet.opFunctor.map f₁.right ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight M X : SSet.{u})).hom).app (op ⦋0⦌) k₁).property
    have hm2 : r₂Op.app (op ⦋0⦌) k₂ ∈ (FunRight Y M).obj (op ⦋0⦌) :=
      ((SSet.opFunctor.map f₂.right ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight Y M : SSet.{u})).hom).app (op ⦋0⦌) k₂).property
    obtain ⟨g₁, hg₁⟩ := (mem_fullSubcategory_obj_zero _ _).1 hm1
    obtain ⟨g₂, hg₂⟩ := (mem_fullSubcategory_obj_zero _ _).1 hm2
    exact ⟨g₁ ≫ g₂, isQuasicategoryLeftAdjoint_comp _ _ _ _ hg₁ hg₂⟩
  let rightMapOp : Z.op ⟶ (FunRight Y X : SSet.{u}) := Subcomplex.lift rawR hRangeR
  let rightMap : Z ⟶ (FunRight Y X : SSet.{u}).op :=
    (SSet.opFunctorCompOpFunctorIso.app Z).inv ≫ SSet.opFunctor.map rightMapOp
  have hRightMapOp : SSet.opFunctor.map rightMap ≫
      (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom = rightMapOp := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  -- Compute `leftFamily leftMap` and `rightFamily rightMap`
  have hLeftFam : leftFamily leftMap =
      lift (lift (fst X Z) (snd X Z ≫ fst K₁ K₂) ≫ leftFamily f₁.left)
        (snd X Z ≫ snd K₁ K₂) ≫ leftFamily f₂.left := by
    unfold leftFamily
    rw [Subcomplex.lift_ι]
    change uncurry (lift (fst K₁ K₂ ≫ f₁.left ≫ (FunLeft X M).ι)
      (snd K₁ K₂ ≫ f₂.left ≫ (FunLeft M Y).ι) ≫ internalComp X M Y) = _
    rw [uncurry_natural_left, internalComp, uncurry_curry]
    have h1a : (X ◁ lift (fst K₁ K₂ ≫ f₁.left ≫ (FunLeft X M).ι)
        (snd K₁ K₂ ≫ f₂.left ≫ (FunLeft M Y).ι)) ≫
        lift (fst X (functorSimplicialSet X M ⊗ functorSimplicialSet M Y))
          (snd X (functorSimplicialSet X M ⊗ functorSimplicialSet M Y) ≫
            fst (functorSimplicialSet X M) (functorSimplicialSet M Y)) =
        lift (fst X Z) (snd X Z ≫ fst K₁ K₂) ≫ (X ◁ (f₁.left ≫ (FunLeft X M).ι)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Z, CartesianMonoidalCategory.whiskerLeft_fst]
      · simp [Z, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    have h1 : (X ◁ lift (fst K₁ K₂ ≫ f₁.left ≫ (FunLeft X M).ι)
        (snd K₁ K₂ ≫ f₂.left ≫ (FunLeft M Y).ι)) ≫
        lift (lift (fst X _) (snd X _ ≫ fst _ _) ≫ (ihom.ev X).app M) (snd X _ ≫ snd _ _) =
        lift (lift (fst X Z) (snd X Z ≫ fst K₁ K₂) ≫ (X ◁ (f₁.left ≫ (FunLeft X M).ι)) ≫
          (ihom.ev X).app M)
          ((snd X Z ≫ snd K₁ K₂) ≫ f₂.left ≫ (FunLeft M Y).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, ← Category.assoc, h1a, Category.assoc]
      · simp [Z, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    rw [← Category.assoc, h1]
    have h2 : lift (lift (fst X Z) (snd X Z ≫ fst K₁ K₂) ≫ (X ◁ (f₁.left ≫ (FunLeft X M).ι)) ≫
          (ihom.ev X).app M)
          ((snd X Z ≫ snd K₁ K₂) ≫ f₂.left ≫ (FunLeft M Y).ι) =
        lift (lift (fst X Z) (snd X Z ≫ fst K₁ K₂) ≫ leftFamily f₁.left)
          (snd X Z ≫ snd K₁ K₂) ≫ (M ◁ (f₂.left ≫ (FunLeft M Y).ι)) := by
      apply CartesianMonoidalCategory.hom_ext
      · change lift _ _ ≫ fst M (functorSimplicialSet M Y) =
          (lift _ _ ≫ (M ◁ (f₂.left ≫ (FunLeft M Y).ι))) ≫ fst M (functorSimplicialSet M Y)
        rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
        rfl
      · simp
    rw [h2, Category.assoc]
    rfl
  have hRightFam : rightFamily rightMap =
      lift (lift (fst Y Z.op) (snd Y Z.op ≫ SSet.opFunctor.map (snd K₁ K₂)) ≫ rightFamily f₂.right)
        (snd Y Z.op ≫ SSet.opFunctor.map (fst K₁ K₂)) ≫ rightFamily f₁.right := by
    unfold rightFamily
    have hRmap : SSet.opFunctor.map rightMap ≫
        SSet.opFunctorCompOpFunctorIso.hom.app (FunRight Y X : SSet.{u}) ≫ (FunRight Y X).ι =
        rawR := by
      change SSet.opFunctor.map rightMap ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫ (FunRight Y X).ι = _
      rw [← Category.assoc, hRightMapOp]
      exact Subcomplex.lift_ι rawR hRangeR
    rw [hRmap]
    change uncurry ((opTensorIso K₁ K₂).hom ≫
      lift (snd K₁.op K₂.op ≫ r₂Op) (fst K₁.op K₂.op ≫ r₁Op) ≫ internalComp Y M X) = _
    rw [uncurry_natural_left, uncurry_natural_left, internalComp, uncurry_curry]
    have h1a : (Y ◁ (opTensorIso K₁ K₂).hom) ≫
        (Y ◁ lift (snd K₁.op K₂.op ≫ r₂Op) (fst K₁.op K₂.op ≫ r₁Op)) ≫
        lift (fst Y (functorSimplicialSet Y M ⊗ functorSimplicialSet M X))
          (snd Y (functorSimplicialSet Y M ⊗ functorSimplicialSet M X) ≫
            fst (functorSimplicialSet Y M) (functorSimplicialSet M X)) =
        lift (fst Y Z.op) (snd Y Z.op ≫ SSet.opFunctor.map (snd K₁ K₂)) ≫ (Y ◁ r₂Op) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Z, CartesianMonoidalCategory.whiskerLeft_fst]
      · simp [Z, opTensorIso, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    have h1 : (Y ◁ (opTensorIso K₁ K₂).hom) ≫
        (Y ◁ lift (snd K₁.op K₂.op ≫ r₂Op) (fst K₁.op K₂.op ≫ r₁Op)) ≫
        lift (lift (fst Y _) (snd Y _ ≫ fst _ _) ≫ (ihom.ev Y).app M) (snd Y _ ≫ snd _ _) =
        lift (lift (fst Y Z.op) (snd Y Z.op ≫ SSet.opFunctor.map (snd K₁ K₂)) ≫
          (Y ◁ r₂Op) ≫ (ihom.ev Y).app M)
          ((snd Y Z.op ≫ SSet.opFunctor.map (fst K₁ K₂)) ≫ r₁Op) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, ← Category.assoc _ _ ((ihom.ev Y).app M),
          ← Category.assoc _ _ ((ihom.ev Y).app M), h1a, Category.assoc]
      · simp [Z, opTensorIso, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (Y ◁ (opTensorIso K₁ K₂).hom), h1]
    have h2 : lift (lift (fst Y Z.op) (snd Y Z.op ≫ SSet.opFunctor.map (snd K₁ K₂)) ≫
          (Y ◁ r₂Op) ≫ (ihom.ev Y).app M)
          ((snd Y Z.op ≫ SSet.opFunctor.map (fst K₁ K₂)) ≫ r₁Op) =
        lift (lift (fst Y Z.op) (snd Y Z.op ≫ SSet.opFunctor.map (snd K₁ K₂)) ≫ rightFamily f₂.right)
          (snd Y Z.op ≫ SSet.opFunctor.map (fst K₁ K₂)) ≫ (M ◁ r₁Op) := by
      apply CartesianMonoidalCategory.hom_ext
      · change lift _ _ ≫ fst M (functorSimplicialSet M X) =
          (lift _ _ ≫ (M ◁ r₁Op)) ≫ fst M (functorSimplicialSet M X)
        rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
        rfl
      · simp
    rw [h2, Category.assoc]
    rfl
  -- Now construct the two homotopies on `W := X ⊗ T Z` and compose them via `exists_comp_homotopies`
  let W := X ⊗ T Z
  let π₁ : T Z ⟶ T K₁ := Tmap (fst K₁ K₂)
  let π₂ : T Z ⟶ T K₂ := Tmap (snd K₁ K₂)
  let mid : W ⟶ X := (X ◁ π₁) ≫ composite f₁.left f₁.right
  let α : SSet.Homotopy (fst X (T Z)) mid :=
    { h := ((X ◁ π₁) ▷ (Δ[1] : SSet.{u})) ≫ f₁.unitFamily.h
      h₀ := by
        change IntervalCorrespondence.intervalFace W 0 ≫ _ = _
        rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
        exact (congrArg ((X ◁ π₁) ≫ ·) f₁.unitFamily.h₀).trans
          (CartesianMonoidalCategory.whiskerLeft_fst _ _)
      h₁ := by
        change IntervalCorrespondence.intervalFace W 1 ≫ _ = _
        rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
        exact congrArg ((X ◁ π₁) ≫ ·) f₁.unitFamily.h₁
      rel := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩; exact False.elim h }
  let gL : W ⟶ M ⊗ T K₂ :=
    lift ((X ◁ (π₁ ≫ tgt K₁)) ≫ leftFamily f₁.left) (snd X (T Z) ≫ π₂)
  let hβ : W ⊗ (Δ[1] : SSet.{u}) ⟶ X :=
    lift ((gL ▷ (Δ[1] : SSet.{u})) ≫ f₂.unitFamily.h)
      (fst W (Δ[1] : SSet.{u}) ≫ snd X (T Z) ≫ π₁ ≫ src K₁) ≫ rightFamily f₁.right
  have hβ₀ : SSet.ι₀ ≫ hβ = mid := by
    change IntervalCorrespondence.intervalFace W 0 ≫ hβ = mid
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← Category.assoc,
      intervalFace_whiskerRight, Category.assoc]
    have h0 : IntervalCorrespondence.intervalFace (M ⊗ T K₂) 0 ≫ f₂.unitFamily.h = fst M (T K₂) :=
      f₂.unitFamily.h₀
    rw [h0]
    have hfst : IntervalCorrespondence.intervalFace W 0 ≫ fst W (Δ[1] : SSet.{u}) = 𝟙 W := by
      simp [IntervalCorrespondence.intervalFace]
    rw [← Category.assoc _ (fst W _), hfst, Category.id_comp]
    unfold mid composite
    rw [← Category.assoc _ _ (rightFamily f₁.right)]
    congr 1
  have hβ₁ : SSet.ι₁ ≫ hβ = composite leftMap rightMap := by
    change IntervalCorrespondence.intervalFace W 1 ≫ hβ = composite leftMap rightMap
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← Category.assoc,
      intervalFace_whiskerRight, Category.assoc]
    have h1 : IntervalCorrespondence.intervalFace (M ⊗ T K₂) 1 ≫ f₂.unitFamily.h =
        composite f₂.left f₂.right := f₂.unitFamily.h₁
    rw [h1]
    have hfst : IntervalCorrespondence.intervalFace W 1 ≫ fst W (Δ[1] : SSet.{u}) = 𝟙 W := by
      simp [IntervalCorrespondence.intervalFace]
    rw [← Category.assoc _ (fst W _), hfst, Category.id_comp]
    unfold composite
    rw [hLeftFam, hRightFam, ← Category.assoc _ _ (rightFamily f₁.right)]
    congr 1
  let β : SSet.Homotopy mid (composite leftMap rightMap) :=
    { h := hβ
      h₀ := hβ₀
      h₁ := hβ₁
      rel := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩; exact False.elim h }
  obtain ⟨γ, hγ⟩ := exists_comp_homotopies α β
  let fam : Families X Y Z :=
    { left := leftMap
      right := rightMap
      unitFamily := γ }
  have hPointwise : fam.IsPointwiseUnit := by
    intro a
    let a₁ : (Δ[0] : SSet.{u}) ⟶ K₁ := a ≫ fst K₁ K₂
    let a₂ : (Δ[0] : SSet.{u}) ⟶ K₂ := a ≫ snd K₁ K₂
    let η := fam.unit a
    let η₁ := f₁.unit a₁
    let η₂ := f₂.unit a₂
    obtain ⟨u₁, hu₁_eq, hu₁⟩ := hf₁ a₁
    obtain ⟨u₂, hu₂_eq, hu₂⟩ := hf₂ a₂
    have hη₁ : η₁.IsUnit := by
      have : u₁ = η₁ := SSet.RelativeMorphism.Homotopy.ext hu₁_eq
      exact this ▸ hu₁
    have hη₂ : η₂.IsUnit := by
      have : u₂ = η₂ := SSet.RelativeMorphism.Homotopy.ext hu₂_eq
      exact this ▸ hu₂
    -- Identify the left and right functors at `a` BEFORE building `η`
    have hL_eq : leftAt leftMap a = leftAt f₁.left a₁ ≫ leftAt f₂.left a₂ := by
      unfold leftAt
      rw [hLeftFam, ← Category.assoc _ _ (leftFamily f₂.left), ← Category.assoc _ _ (leftFamily f₂.left)]
      congr 1
    have hR_eq : rightAt rightMap a = rightAt f₂.right a₂ ≫ rightAt f₁.right a₁ := by
      unfold rightAt
      rw [hRightFam, ← Category.assoc _ _ (rightFamily f₁.right), ← Category.assoc _ _ (rightFamily f₁.right)]
      congr 1
    let hh : X ⊗ (Δ[1] : SSet.{u}) ⟶ X := η.h
    change IsUniversalUnit (leftAt leftMap a) (rightAt rightMap a) hh
    rw [hL_eq, hR_eq]
    let η' : AdjunctionUnitTransformation (leftAt f₁.left a₁ ≫ leftAt f₂.left a₂)
        (rightAt f₂.right a₂ ≫ rightAt f₁.right a₁) :=
      { h := hh
        h₀ := η.h₀
        h₁ := by change SSet.ι₁ ≫ η.h = _; rw [η.h₁, hL_eq, hR_eq, Category.assoc]; rfl
        rel := η.rel }
    refine ⟨η', rfl, (AdjunctionUnitTransformation.isUnit_iff_isIso_geometricHomMap η').2 fun x y ↦ ?_⟩
    -- Compare the component of `η'` at `x` with `η₁.component x` followed by `(η₂.component (L₁ x)).map R₁`
    let w : W _⦋0⦌ := (x, (twistedPoint ≫ Tmap a).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))
    have hw_snd : (SSet.const w : (Δ[1] : SSet.{u}) ⟶ W) ≫ snd X (T Z) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ twistedPoint ≫ Tmap a := by
      have hw2 : SSet.const w.2 = twistedPoint ≫ Tmap a := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      rw [SSet.const_comp, ← hw2, SSet.comp_const]
      rfl
    obtain ⟨comp_w⟩ := hγ w
    have hComp_η : (η'.component x).edge = (atVertex γ w).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [AdjunctionUnitTransformation.component_yoneda, simplicialHomotopy_component_yoneda]
      change IntervalCorrespondence.intervalEdge x ≫
        (atPoint X (twistedPoint ≫ Tmap a) ▷ (Δ[1] : SSet.{u})) ≫ γ.h =
        IntervalCorrespondence.intervalEdge w ≫ γ.h
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalEdge,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, atPoint_fst, Category.comp_id]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl
        · rw [Category.assoc]
          have h1 : atPoint X (twistedPoint ≫ Tmap a) ≫ snd X (T Z) =
              stdSimplex.isTerminalObj₀.from X ≫ twistedPoint ≫ Tmap a :=
            CartesianMonoidalCategory.lift_snd _ _
          rw [h1, ← Category.assoc]
          have ht : SSet.const x ≫ stdSimplex.isTerminalObj₀.from X =
              stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [ht, hw_snd]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalEdge,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    have hComp_α : (η₁.component x).edge = (atVertex α w).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [AdjunctionUnitTransformation.component_yoneda, simplicialHomotopy_component_yoneda]
      change IntervalCorrespondence.intervalEdge x ≫
        (atPoint X (twistedPoint ≫ Tmap a₁) ▷ (Δ[1] : SSet.{u})) ≫ f₁.unitFamily.h =
        IntervalCorrespondence.intervalEdge w ≫ ((X ◁ π₁) ▷ (Δ[1] : SSet.{u})) ≫ f₁.unitFamily.h
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalEdge,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst_assoc]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, atPoint_fst, Category.comp_id,
            Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
          have h1 : atPoint X (twistedPoint ≫ Tmap a₁) ≫ snd X (T K₁) =
              stdSimplex.isTerminalObj₀.from X ≫ twistedPoint ≫ Tmap a₁ :=
            CartesianMonoidalCategory.lift_snd _ _
          rw [h1, ← Category.assoc]
          have ht : SSet.const x ≫ stdSimplex.isTerminalObj₀.from X =
              stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          have hTa : Tmap a₁ = Tmap a ≫ π₁ := Tmap_comp a (fst K₁ K₂)
          rw [ht, hTa, ← Category.assoc (SSet.const w), hw_snd, Category.assoc, Category.assoc]
      · simp [W, IntervalCorrespondence.intervalEdge]
    have hComp_β : ((η₂.component ((leftAt f₁.left a₁).app (op ⦋0⦌) x)).map (rightAt f₁.right a₁)).edge =
        (atVertex β w).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        AdjunctionUnitTransformation.component_yoneda, simplicialHomotopy_component_yoneda]
      change (IntervalCorrespondence.intervalEdge ((leftAt f₁.left a₁).app (op ⦋0⦌) x) ≫
        (atPoint M (twistedPoint ≫ Tmap a₂) ▷ (Δ[1] : SSet.{u})) ≫ f₂.unitFamily.h) ≫
        rightAt f₁.right a₁ =
        IntervalCorrespondence.intervalEdge w ≫ hβ
      unfold hβ rightAt
      rw [← Category.assoc _ _ (rightFamily f₁.right), ← Category.assoc _ _ (rightFamily f₁.right)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, atPoint_fst, Category.comp_id, Category.assoc,
          CartesianMonoidalCategory.lift_fst, ← Category.assoc _ _ f₂.unitFamily.h,
          ← Category.assoc _ _ f₂.unitFamily.h]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalEdge,
            CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst_assoc]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, atPoint_fst, Category.comp_id,
              Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc]
            have hL1 : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ≫ atPoint X (twistedPoint ≫ Tmap a) ≫
                (X ◁ (π₁ ≫ tgt K₁)) ≫ leftFamily f₁.left =
                SSet.const ((leftAt f₁.left a₁).app (op ⦋0⦌) x) := by
              have hpt : atPoint X (twistedPoint ≫ Tmap a) ≫ (X ◁ (π₁ ≫ tgt K₁)) =
                  atPoint X a₁ := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [atPoint_fst, CartesianMonoidalCategory.whiskerLeft_fst]
                · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                    ← Category.assoc]
                  have h1 : atPoint X (twistedPoint ≫ Tmap a) ≫ snd X (T Z) =
                      stdSimplex.isTerminalObj₀.from X ≫ twistedPoint ≫ Tmap a :=
                    CartesianMonoidalCategory.lift_snd _ _
                  have h2 : atPoint X a₁ ≫ snd X K₁ = stdSimplex.isTerminalObj₀.from X ≫ a₁ :=
                    CartesianMonoidalCategory.lift_snd _ _
                  rw [h1, h2, Category.assoc, Category.assoc, ← Category.assoc (Tmap a),
                    ← Tmap_comp, tgt_naturality a₁, ← Category.assoc twistedPoint, twistedPoint_tgt,
                    Category.id_comp]
              rw [← Category.assoc (atPoint _ _), hpt]
              exact SSet.const_comp x (leftAt f₁.left a₁)
            have hw1 : (SSet.const w : (Δ[1] : SSet.{u}) ⟶ W) =
                SSet.const x ≫ atPoint X (twistedPoint ≫ Tmap a) := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, atPoint_fst, Category.comp_id]
                apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl
              · have h1 : atPoint X (twistedPoint ≫ Tmap a) ≫ snd X (T Z) =
                    stdSimplex.isTerminalObj₀.from X ≫ twistedPoint ≫ Tmap a :=
                  CartesianMonoidalCategory.lift_snd _ _
                rw [Category.assoc, h1, ← Category.assoc]
                have ht : SSet.const x ≫ stdSimplex.isTerminalObj₀.from X =
                    stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
                  stdSimplex.isTerminalObj₀.hom_ext _ _
                rw [ht, hw_snd]
            rw [hw1, Category.assoc, Category.assoc, hL1]
          · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd]
            have h1 : atPoint M (twistedPoint ≫ Tmap a₂) ≫ snd M (T K₂) =
                stdSimplex.isTerminalObj₀.from M ≫ twistedPoint ≫ Tmap a₂ :=
              CartesianMonoidalCategory.lift_snd _ _
            rw [h1, ← Category.assoc]
            have ht : SSet.const ((leftAt f₁.left a₁).app (op ⦋0⦌) x) ≫
                stdSimplex.isTerminalObj₀.from M =
                stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            have hTa2 : Tmap a₂ = Tmap a ≫ π₂ := Tmap_comp a (snd K₁ K₂)
            rw [ht, hTa2, ← Category.assoc (SSet.const w), hw_snd, Category.assoc, Category.assoc]
        · simp [W, IntervalCorrespondence.intervalEdge]
      · rw [Category.assoc (IntervalCorrespondence.intervalEdge w), CartesianMonoidalCategory.lift_snd]
        have h1 : atPoint M (opPoint ≫ SSet.opFunctor.map a₁) ≫ snd M K₁.op =
            stdSimplex.isTerminalObj₀.from M ≫ opPoint ≫ SSet.opFunctor.map a₁ :=
          CartesianMonoidalCategory.lift_snd _ _
        rw [Category.assoc, Category.assoc, h1, ← Category.assoc, ← Category.assoc]
        have ht : (IntervalCorrespondence.intervalEdge ((leftAt f₁.left a₁).app (op ⦋0⦌) x) ≫
            (atPoint M (twistedPoint ≫ Tmap a₂) ▷ (Δ[1] : SSet.{u})) ≫ f₂.unitFamily.h) ≫
            stdSimplex.isTerminalObj₀.from M =
            stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [ht]
        have hw2 : IntervalCorrespondence.intervalEdge w ≫ fst W (Δ[1] : SSet.{u}) ≫
            snd X (T Z) ≫ π₁ ≫ src K₁ =
            stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ opPoint ≫ SSet.opFunctor.map a₁ := by
          have hsrc : twistedPoint ≫ Tmap a ≫ π₁ ≫ src K₁ = opPoint ≫ SSet.opFunctor.map a₁ := by
            rw [← Category.assoc (Tmap a), ← Tmap_comp, src_naturality a₁, ← Category.assoc,
              twistedPoint_src]
          rw [← hsrc, ← Category.assoc (IntervalCorrespondence.intervalEdge w),
            IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_fst,
            ← Category.assoc (SSet.const w), hw_snd]
          simp only [Category.assoc]
        rw [hw2]
    -- Use `eEdge_comp` to factor `η'.geometricHomMap x y` as `η₂.geometricHomMap (L₁ x) y ≫ η₁.geometricHomMap x (R₂ y)`
    have hCompStruct : (η₁.component x).CompStruct
        ((η₂.component ((leftAt f₁.left a₁).app (op ⦋0⦌) x)).map (rightAt f₁.right a₁))
        (η'.component x) :=
      comp_w.ofEq hComp_α.symm hComp_β.symm hComp_η.symm
    have hEdgeEq : eEdge (η'.component x) =
        eEdge (η₁.component x) ≫
          eEdge ((η₂.component ((leftAt f₁.left a₁).app (op ⦋0⦌) x)).map (rightAt f₁.right a₁)) :=
      (eEdge_comp hCompStruct).symm
    have hIso1 := η₁.isIso_geometricHomMap hη₁ x ((rightAt f₂.right a₂).app (op ⦋0⦌) y)
    have hIso2 := η₂.isIso_geometricHomMap hη₂ ((leftAt f₁.left a₁).app (op ⦋0⦌) x) y
    have hFactor : η'.geometricHomMap x y =
        η₂.geometricHomMap ((leftAt f₁.left a₁).app (op ⦋0⦌) x) y ≫
          η₁.geometricHomMap x ((rightAt f₂.right a₂).app (op ⦋0⦌) y) := by
      rw [AdjunctionUnitTransformation.geometricHomMap_eq,
        AdjunctionUnitTransformation.geometricHomMap_eq,
        AdjunctionUnitTransformation.geometricHomMap_eq]
      change homotopyHomMap (rightAt f₂.right a₂ ≫ rightAt f₁.right a₁) _ _ ≫
          preHom (eEdge (η'.component x)) _ =
        (homotopyHomMap (rightAt f₂.right a₂) _ _ ≫
          preHom (eEdge (η₂.component ((leftAt f₁.left a₁).app (op ⦋0⦌) x))) _) ≫
        homotopyHomMap (rightAt f₁.right a₁) _ _ ≫
          preHom (eEdge (η₁.component x)) _
      rw [hEdgeEq, eHomWhiskerRight_comp]
      have hRcomp := (homotopyHomMap_comp (rightAt f₂.right a₂) (rightAt f₁.right a₁)
        (rightAt f₂.right a₂ ≫ rightAt f₁.right a₁)
        (x := (leftAt f₂.left a₂).app (op ⦋0⦌) ((leftAt f₁.left a₁).app (op ⦋0⦌) x)) (y := y)
        rfl rfl rfl rfl rfl rfl rfl).symm
      rw [hRcomp, Category.assoc, ← Category.assoc (homotopyHomMap (rightAt f₁.right a₁) _ _)]
      have hPre := preHom_map (rightAt f₁.right a₁)
        (η₂.component ((leftAt f₁.left a₁).app (op ⦋0⦌) x))
        ((rightAt f₂.right a₂).app (op ⦋0⦌) y)
      change preHom (eEdge (η₂.component ((leftAt f₁.left a₁).app (op ⦋0⦌) x)))
          (SimplicialMap.homotopyEnrichmentVertex M ((rightAt f₂.right a₂).app (op ⦋0⦌) y)) ≫
          homotopyHomMap (rightAt f₁.right a₁) (x := (leftAt f₁.left a₁).app (op ⦋0⦌) x)
            (y := (rightAt f₂.right a₂).app (op ⦋0⦌) y) rfl rfl =
        homotopyHomMap (rightAt f₁.right a₁)
            (x := (leftAt f₂.left a₂ ≫ rightAt f₂.right a₂).app (op ⦋0⦌)
              ((leftAt f₁.left a₁).app (op ⦋0⦌) x))
            (y := (rightAt f₂.right a₂).app (op ⦋0⦌) y) rfl rfl ≫
          preHom (eEdge ((η₂.component ((leftAt f₁.left a₁).app (op ⦋0⦌) x)).map (rightAt f₁.right a₁)))
            (SimplicialMap.homotopyEnrichmentVertex X
              ((rightAt f₂.right a₂ ≫ rightAt f₁.right a₁).app (op ⦋0⦌) y)) at hPre
      rw [← hPre, Category.assoc, Category.assoc]
    rw [hFactor]
    infer_instance
  refine ⟨fam.toPairedMap hPointwise, ?_, ?_⟩
  · rw [← Category.assoc, Families.toPairedMap_left]
    exact Subcomplex.lift_ι rawL hRangeL
  · rw [← Category.assoc, Families.toPairedMap_right]
    change SSet.opFunctor.map rightMap ≫
      (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫ (FunRight Y X).ι = _
    rw [← Category.assoc, hRightMapOp]
    exact Subcomplex.lift_ι rawR hRangeR

/-! ### Adjoint duality compatibility for HTT Proposition 6.3.4.9 -/
/-- **The duality square.** For a paired family `e : K ⟶ Fun_*(M, X)` and `eL : Kᵒᵖ ⟶ Fun^*(X, M)`
witnessed by `p : Kᵒᵖ ⟶ Paired X M`, and for the antiequivalences `ΦMY`, `ΦXY` given by sections
of the left endpoint projections, the two routes `Fun^*(M, Y) ⟶ Fun(Kᵒᵖ, Fun_*(Y, X)ᵒᵖ)` are
homotopic: postcomposition with `e` corresponds to precomposition with `eL`. -/
theorem areHomotopic_geometricPostcomposition_algebraicPrecomposition
    {K X M Y : SSet.{u}} [X.Quasicategory] [M.Quasicategory] [Y.Quasicategory]
    (e : K ⟶ (geometricMorphisms M X : SSet.{u}))
    (eL : K.op ⟶ (algebraicMorphisms X M : SSet.{u}))
    (p : K.op ⟶ Paired X M)
    (hpL : p ≫ leftEndpoint X M = eL ≫ algebraicToFunLeft X M)
    (hpR : p ≫ rightEndpoint X M = SSet.opFunctor.map (e ≫ geometricToFunRight M X))
    (sMY : (FunLeft M Y : SSet.{u}) ⟶ Paired M Y) (hsMY : sMY ≫ leftEndpoint M Y = 𝟙 _)
    (ΦMY : (algebraicMorphisms M Y : SSet.{u}) ⟶ (geometricMorphisms Y M : SSet.{u}).op)
    (hΦMY : ΦMY ≫ SSet.opFunctor.map (geometricToFunRight Y M) =
      algebraicToFunLeft M Y ≫ sMY ≫ rightEndpoint M Y)
    (sXY : (FunLeft X Y : SSet.{u}) ⟶ Paired X Y) (hsXY : sXY ≫ leftEndpoint X Y = 𝟙 _)
    (ΦXY : (algebraicMorphisms X Y : SSet.{u}) ⟶ (geometricMorphisms Y X : SSet.{u}).op)
    (hΦXY : ΦXY ≫ SSet.opFunctor.map (geometricToFunRight Y X) =
      algebraicToFunLeft X Y ≫ sXY ≫ rightEndpoint X Y) :
    AreHomotopic
      (ΦMY ≫ SSet.opFunctor.map (geometricPostcomposition e Y) ≫
        (functorSimplicialSetOpIso K (geometricMorphisms Y X : SSet.{u})).hom)
      (algebraicPrecomposition eL Y ≫ (ihom K.op).map ΦXY) := by
  let : (algebraicMorphisms M Y : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory M Y
  let : (algebraicMorphisms X Y : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory X Y
  let : (geometricMorphisms Y M : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory Y M
  let : (geometricMorphisms Y X : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory Y X
  let : (geometricMorphisms Y M : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (geometricMorphisms Y X : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (functorSimplicialSet K.op (algebraicMorphisms X Y : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K.op (geometricMorphisms Y X : SSet.{u}).op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op.Quasicategory :=
    HigherToposTheory.quasicategory_op
  -- Compose `p : K.op ⟶ Paired X M` with `algebraicToFunLeft M Y ≫ sMY : Fun^*(M, Y) ⟶ Paired M Y`
  obtain ⟨q, hqL, hqR⟩ := exists_composePaired p (algebraicToFunLeft M Y ≫ sMY)
  let q' : K.op ⊗ (algebraicMorphisms M Y : SSet.{u}) ⟶ Paired X Y :=
    uncurry (algebraicPrecomposition eL Y) ≫ algebraicToFunLeft X Y ≫ sXY
  have hSameLeft : q ≫ leftEndpoint X Y = q' ≫ leftEndpoint X Y := by
    apply (cancel_mono (FunLeft X Y).ι).1
    rw [Category.assoc, hqL]
    have hq'L : q' ≫ leftEndpoint X Y ≫ (FunLeft X Y).ι =
        uncurry (algebraicPrecomposition eL Y) ≫ (algebraicMorphisms X Y).ι := by
      simp only [q', Category.assoc]
      rw [← Category.assoc sXY, hsXY, Category.id_comp, algebraicToFunLeft_ι]
    rw [Category.assoc q', hq'L]
    unfold algebraicPrecomposition
    rw [uncurry_curry, Subcomplex.lift_ι]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        ← Category.assoc p, hpL, Category.assoc, algebraicToFunLeft_ι]
    · rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        Category.assoc (algebraicToFunLeft M Y), ← Category.assoc sMY, hsMY, Category.id_comp,
        algebraicToFunLeft_ι]
  -- Compare `q` and `q'` on `rightEndpoint X Y` via trivial Kan lifting
  have hHomRight : AreHomotopic (q ≫ rightEndpoint X Y) (q' ≫ rightEndpoint X Y) :=
    two_maps_same_leftEndpoint_homotopic hSameLeft
  -- Identify `q' ≫ rightEndpoint X Y` with the top-right route of the duality square
  let topRoute : (algebraicMorphisms M Y : SSet.{u}) ⟶
      functorSimplicialSet K.op (geometricMorphisms Y X : SSet.{u}).op :=
    algebraicPrecomposition eL Y ≫ (ihom K.op).map ΦXY
  let botRoute : (algebraicMorphisms M Y : SSet.{u}) ⟶
      functorSimplicialSet K.op (geometricMorphisms Y X : SSet.{u}).op :=
    ΦMY ≫ SSet.opFunctor.map (geometricPostcomposition e Y) ≫
      (functorSimplicialSetOpIso K (geometricMorphisms Y X : SSet.{u})).hom
  have hq'_right : q' ≫ rightEndpoint X Y =
      uncurry topRoute ≫ SSet.opFunctor.map (geometricToFunRight Y X) := by
    simp only [q', topRoute, Category.assoc, hΦXY, uncurry_natural_right]
  have hq_right : q ≫ rightEndpoint X Y =
      uncurry botRoute ≫ SSet.opFunctor.map (geometricToFunRight Y X) := by
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    apply (cancel_mono ((SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫
      (FunRight Y X).ι)).1
    have hLHS : SSet.opFunctor.map (q ≫ rightEndpoint X Y) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫ (FunRight Y X).ι =
        (opTensorIso K.op (algebraicMorphisms M Y : SSet.{u})).hom ≫
        lift (X := functorSimplicialSet Y M) (Y := functorSimplicialSet M X)
          (snd K.op.op (algebraicMorphisms M Y : SSet.{u}).op ≫
            SSet.opFunctor.map ΦMY ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom ≫
            (geometricMorphisms Y M).ι)
          (fst K.op.op (algebraicMorphisms M Y : SSet.{u}).op ≫
            (SSet.opFunctorCompOpFunctorIso.app K).hom ≫ e ≫ (geometricMorphisms M X).ι) ≫
        internalComp Y M X := by
      rw [hqR]
      congr 1; congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
        congr 1
        rw [Category.assoc (algebraicToFunLeft M Y), ← hΦMY, SSet.opFunctor.map_comp,
          Category.assoc]
        have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricToFunRight Y M)
        change SSet.opFunctor.map (SSet.opFunctor.map (geometricToFunRight Y M)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (FunRight Y M : SSet.{u})).hom =
          (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
            geometricToFunRight Y M at hnat
        rw [← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hnat,
          Category.assoc, geometricToFunRight_ι]
      · rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        congr 1
        rw [hpR]
        have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality (e ≫ geometricToFunRight M X)
        change SSet.opFunctor.map (SSet.opFunctor.map (e ≫ geometricToFunRight M X)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (FunRight M X : SSet.{u})).hom =
          (SSet.opFunctorCompOpFunctorIso.app K).hom ≫ e ≫ geometricToFunRight M X at hnat
        rw [← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hnat,
          Category.assoc, Category.assoc, geometricToFunRight_ι]
    -- Show the RHS agrees with `hLHS` using the defining property of `functorSimplicialSetOpIso`
    have hRHS : SSet.opFunctor.map (uncurry botRoute ≫ SSet.opFunctor.map (geometricToFunRight Y X)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫ (FunRight Y X).ι =
        (opTensorIso K.op (algebraicMorphisms M Y : SSet.{u})).hom ≫
        lift (X := functorSimplicialSet Y M) (Y := functorSimplicialSet M X)
          (snd K.op.op (algebraicMorphisms M Y : SSet.{u}).op ≫
            SSet.opFunctor.map ΦMY ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom ≫
            (geometricMorphisms Y M).ι)
          (fst K.op.op (algebraicMorphisms M Y : SSet.{u}).op ≫
            (SSet.opFunctorCompOpFunctorIso.app K).hom ≫ e ≫ (geometricMorphisms M X).ι) ≫
        internalComp Y M X := by
      -- Unwind `functorSimplicialSetOpIso` on `uncurry botRoute`
      let eOp := functorSimplicialSetOpIso K (geometricMorphisms Y X : SSet.{u})
      have hMate := conjugateEquiv_counit
        (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction K))
        ((ihom.adjunction K.op).comp SSet.opEquivalence.toAdjunction)
        (HigherToposTheory.oppositeTensorLeftIso K).hom (geometricMorphisms Y X : SSet.{u})
      -- Easier: verify degreewise / via `opFunctor.map (uncurry eOp.hom)`
      have hEv : SSet.opFunctor.map (uncurry eOp.hom) ≫
          (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y X : SSet.{u})).hom =
          (opTensorIso K.op (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op).hom ≫
            ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
              (SSet.opFunctorCompOpFunctorIso.app _).hom) ≫
            (ihom.ev K).app (geometricMorphisms Y X : SSet.{u}) := by
        rw [uncurry_eq, SSet.opFunctor.map_comp, Category.assoc]
        rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hMate
        change SSet.opFunctor.map (K.op ◁ eOp.hom) ≫
          SSet.opFunctor.map ((ihom.ev K.op).app (geometricMorphisms Y X : SSet.{u}).op) ≫
          (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y X : SSet.{u})).hom =
          (CartesianMonoidalCategory.prodComparison SSet.opFunctor K.op
              (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op ≫
            ((SSet.opFunctorCompOpFunctorIso.app K).hom ▷
              (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op.op)) ≫
          (K ◁ (SSet.opFunctorCompOpFunctorIso.app
            (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u}))).hom) ≫
          (ihom.ev K).app (geometricMorphisms Y X : SSet.{u}) at hMate
        rw [hMate, Category.assoc]
        have hComp : CartesianMonoidalCategory.prodComparison SSet.opFunctor K.op
              (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op ≫
            ((SSet.opFunctorCompOpFunctorIso.app K).hom ▷ _) ≫
            (K ◁ (SSet.opFunctorCompOpFunctorIso.app
              (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u}))).hom) =
            (opTensorIso K.op (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op).hom ≫
            ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
              (SSet.opFunctorCompOpFunctorIso.app
                (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u}))).hom) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [opTensorIso, CartesianMonoidalCategory.prodComparison]
          · simp [opTensorIso, CartesianMonoidalCategory.prodComparison]
        have hComp' := congrArg (· ≫ (ihom.ev K).app (geometricMorphisms Y X : SSet.{u})) hComp
        simpa only [Category.assoc] using hComp'
      have hNatG := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricToFunRight Y X)
      change SSet.opFunctor.map (SSet.opFunctor.map (geometricToFunRight Y X)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom =
        (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y X : SSet.{u})).hom ≫
          geometricToFunRight Y X at hNatG
      rw [SSet.opFunctor.map_comp, Category.assoc,
        ← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hNatG, Category.assoc,
        geometricToFunRight_ι]
      simp only [botRoute, uncurry_natural_left, SSet.opFunctor.map_comp, Category.assoc]
      rw [← Category.assoc (SSet.opFunctor.map (uncurry eOp.hom)), hEv]
      have hNatPost := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricPostcomposition e Y)
      change SSet.opFunctor.map (SSet.opFunctor.map (geometricPostcomposition e Y)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u}))).hom =
        (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
          geometricPostcomposition e Y at hNatPost
      have hComm : SSet.opFunctor.map (K.op ◁ ΦMY) ≫
          SSet.opFunctor.map (K.op ◁ SSet.opFunctor.map (geometricPostcomposition e Y)) ≫
          (opTensorIso K.op (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op).hom ≫
          ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
            (SSet.opFunctorCompOpFunctorIso.app (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u}))).hom) =
          (opTensorIso K.op (algebraicMorphisms M Y : SSet.{u})).hom ≫
          ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
            (SSet.opFunctor.map ΦMY ≫ (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom)) ≫
          (K ◁ geometricPostcomposition e Y) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hNatPost d)
            ((SSet.opFunctor.map ΦMY).app d ((SSet.opFunctor.map (snd K.op (algebraicMorphisms M Y : SSet.{u}))).app d x))
          exact hx
      have hLHS' : SSet.opFunctor.map (K.op ◁ ΦMY) ≫
          SSet.opFunctor.map (K.op ◁ SSet.opFunctor.map (geometricPostcomposition e Y)) ≫
          ((opTensorIso K.op (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op).hom ≫
            ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
              (SSet.opFunctorCompOpFunctorIso.app (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u}))).hom) ≫
            (ihom.ev K).app (geometricMorphisms Y X : SSet.{u})) ≫
          (geometricMorphisms Y X).ι =
          (opTensorIso K.op (algebraicMorphisms M Y : SSet.{u})).hom ≫
          ((SSet.opFunctorCompOpFunctorIso.app K).hom ⊗ₘ
            (SSet.opFunctor.map ΦMY ≫ (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom)) ≫
          uncurry (geometricPostcomposition e Y) ≫ (geometricMorphisms Y X).ι := by
        rw [uncurry_eq]
        dsimp only [Functor.id_obj]
        have hC := congrArg (· ≫ (ihom.ev K).app (geometricMorphisms Y X : SSet.{u}) ≫
          (geometricMorphisms Y X).ι) hComm
        simpa only [Category.assoc] using hC
      rw [hLHS']
      unfold geometricPostcomposition
      rw [uncurry_curry, Subcomplex.lift_ι, ← Category.assoc _ (lift _ _) (internalComp Y M X)]
      congr 1
    change SSet.opFunctor.map (q ≫ rightEndpoint X Y) ≫ _ =
      SSet.opFunctor.map (uncurry botRoute ≫ SSet.opFunctor.map (geometricToFunRight Y X)) ≫ _
    rw [hLHS, hRHS]
  -- Transfer the homotopy from `(FunRight Y X).op` back into `(geometricMorphisms Y X).op`
  -- and curry to get `AreHomotopic botRoute topRoute`
  have hHomUncurry : AreHomotopic (uncurry botRoute) (uncurry topRoute) := by
    rw [hq_right, hq'_right] at hHomRight
    let : (FunRight Y X : SSet.{u}).op.Quasicategory := rightQuasicategory
    let J := SSet.coherentIso.{u}
    let : J.KanComplex := coherentIso_kanComplex
    obtain ⟨H, hH₀, hH₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hHomRight
    -- Lift `H` from `(FunRight Y X).op` into `(geometricMorphisms Y X).op` via `op_fullSubcategory_lift`
    let Hbase : (K.op ⊗ (algebraicMorphisms M Y : SSet.{u})) ⊗ J ⟶ (functorSimplicialSet Y X).op :=
      H ≫ SSet.opFunctor.map (FunRight Y X).ι
    have hLand : ∀ v : ((K.op ⊗ (algebraicMorphisms M Y : SSet.{u})) ⊗ J) _⦋0⦌,
        SSet.opObjEquiv (Hbase.app (op ⦋0⦌) v) ∈ (geometricMorphisms Y X).obj (op ⦋0⦌) := by
      rintro ⟨u, j⟩
      -- Every vertex `j` of `J = coherentIso` is homotopic to `x₀` in `J`
      -- Hence `H(u, j)` is isomorphic to `H(u, x₀) = (uncurry botRoute)(u)` in `(FunRight Y X).op`
      have hj0 : Nonempty (HomotopyCategory.mk SSet.coherentIso.x₀ ≅ HomotopyCategory.mk j) := by
        let eT : (⊤_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
          terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
        have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp
            (stdSimplex.isTerminalObj₀.from J) := by
          have hfac : stdSimplex.isTerminalObj₀.from J = terminal.from J ≫ eT.hom :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hfac]
          intro U V i hi
          have := SSet.coherentIso.rlp_terminal_from i hi
          infer_instance
        have hTerm : SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from J) :=
          SSet.categoricalEquivalence_of_rlp_monomorphisms htriv
        have hFF : SimplicialMap.IsFullyFaithful (stdSimplex.isTerminalObj₀.from J) :=
          (SimplicialMap.isGeometricEquivalence_iff (stdSimplex.isTerminalObj₀.from J)).1
            ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hTerm) |>.1
        obtain ⟨ff⟩ := hFF.ordinary
        have heqT : (stdSimplex.isTerminalObj₀.from J).app (op ⦋0⦌) SSet.coherentIso.x₀ =
            (stdSimplex.isTerminalObj₀.from J).app (op ⦋0⦌) j :=
          stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        exact ⟨ff.preimageIso (eqToIso (congrArg HomotopyCategory.mk heqT))⟩
      obtain ⟨isoJ⟩ := hj0
      let sliceU : J ⟶ (K.op ⊗ (algebraicMorphisms M Y : SSet.{u})) ⊗ J :=
        lift (SSet.const u) (𝟙 J)
      have hApp (j' : J _⦋0⦌) : (sliceU ≫ Hbase).app (op ⦋0⦌) j' = Hbase.app (op ⦋0⦌) (u, j') := by
        have h1 : SSet.yonedaEquiv.symm j' ≫ sliceU =
            lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm j') := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
              CartesianMonoidalCategory.lift_fst, SSet.comp_const]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
          · simp [sliceU]
        calc
          (sliceU ≫ Hbase).app (op ⦋0⦌) j'
            = SSet.yonedaEquiv (SSet.yonedaEquiv.symm j' ≫ sliceU ≫ Hbase) := by
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm j') ≫ Hbase) := by
              rw [← Category.assoc, h1]
          _ = Hbase.app (op ⦋0⦌) (u, j') := by
              rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_symm]
      have isoF := (mapHomotopyCategory (sliceU ≫ Hbase)).mapIso isoJ
      have h0eq : (sliceU ≫ Hbase).app (op ⦋0⦌) SSet.coherentIso.x₀ =
          (uncurry botRoute ≫ SSet.opFunctor.map (geometricMorphisms Y X).ι).app (op ⦋0⦌) u := by
        have hcomp : lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ Hbase =
            uncurry botRoute ≫ SSet.opFunctor.map (geometricMorphisms Y X).ι := by
          dsimp only [Hbase]
          rw [← Category.assoc, hH₀, Category.assoc, ← SSet.opFunctor.map_comp,
            geometricToFunRight_ι]
        have hu := congrArg (fun m ↦ m.app (op ⦋0⦌) u) hcomp
        have h2 : (lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ Hbase).app (op ⦋0⦌) u =
            Hbase.app (op ⦋0⦌) (u, SSet.coherentIso.x₀) := by
          have h1 : SSet.yonedaEquiv.symm u ≫ lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) =
              lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
                CartesianMonoidalCategory.lift_snd, SSet.comp_const]
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
          calc
            (lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ Hbase).app (op ⦋0⦌) u
              = SSet.yonedaEquiv (SSet.yonedaEquiv.symm u ≫
                  lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ Hbase) := by
                rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm u)
                  (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) ≫ Hbase) := by
                rw [← Category.assoc, h1]
            _ = Hbase.app (op ⦋0⦌) (u, SSet.coherentIso.x₀) := by
                rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_symm]
        rw [hApp, ← h2, hu]
        rfl
      have hjeq : (sliceU ≫ Hbase).app (op ⦋0⦌) j = Hbase.app (op ⦋0⦌) (u, j) := hApp j
      let : (functorSimplicialSet Y X).Quasicategory := functorSimplicialSet_quasicategory Y X
      have hHom : AreHomotopic
          (geometricVertexFunctor (SSet.opObjEquiv ((uncurry botRoute).app (op ⦋0⦌) u)))
          (functorSimplicialSetVertexEquiv Y X (SSet.opObjEquiv (Hbase.app (op ⦋0⦌) (u, j)))) := by
        have iso2 : HomotopyCategory.mk
            ((uncurry botRoute ≫ SSet.opFunctor.map (geometricMorphisms Y X).ι).app (op ⦋0⦌) u) ≅
            HomotopyCategory.mk (Hbase.app (op ⦋0⦌) (u, j)) :=
          eqToIso (congrArg HomotopyCategory.mk h0eq.symm) ≪≫ isoF ≪≫
            eqToIso (congrArg HomotopyCategory.mk hjeq)
        have h3 := op_nonempty_iso_homotopyCategory ⟨iso2⟩
        change Nonempty (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv Y X).symm _) ≅
          HomotopyCategory.mk ((functorSimplicialSetVertexEquiv Y X).symm _))
        simp only [geometricVertexFunctor, Equiv.symm_apply_apply]
        exact h3
      rw [mem_geometricMorphisms_vertex]
      exact (isGeometricPushforward_geometricVertexFunctor
        (SSet.opObjEquiv ((uncurry botRoute).app (op ⦋0⦌) u))).of_areHomotopic hHom
    -- Build the lifted cylinder `H' : (K.op ⊗ Fun^*(M, Y)) ⊗ J ⟶ (geometricMorphisms Y X).op`
    obtain ⟨H', hH'base⟩ : ∃ H' : (K.op ⊗ (algebraicMorphisms M Y : SSet.{u})) ⊗ J ⟶
        (geometricMorphisms Y X : SSet.{u}).op,
        H' ≫ SSet.opFunctor.map (geometricMorphisms Y X).ι = Hbase :=
      op_fullSubcategory_lift Hbase hLand
    have hMono : Mono (SSet.opFunctor.map (geometricMorphisms Y X).ι) := by
      let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
      exact Functor.map_mono SSet.opFunctor _
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨H', ?_, ?_⟩
    · apply (cancel_mono (SSet.opFunctor.map (geometricMorphisms Y X).ι)).1
      rw [Category.assoc, hH'base, ← Category.assoc, hH₀, Category.assoc,
        ← SSet.opFunctor.map_comp, geometricToFunRight_ι]
    · apply (cancel_mono (SSet.opFunctor.map (geometricMorphisms Y X).ι)).1
      rw [Category.assoc, hH'base, ← Category.assoc, hH₁, Category.assoc,
        ← SSet.opFunctor.map_comp, geometricToFunRight_ι]
  have hHomRoute : AreHomotopic botRoute topRoute := by
    let J := SSet.coherentIso.{u}
    let : J.KanComplex := coherentIso_kanComplex
    obtain ⟨H, hH₀, hH₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hHomUncurry
    let A := (algebraicMorphisms M Y : SSet.{u})
    let Hc : A ⊗ J ⟶
        functorSimplicialSet K.op (geometricMorphisms Y X : SSet.{u}).op :=
      curry (lift (lift (fst K.op (A ⊗ J)) (snd K.op (A ⊗ J) ≫ fst A J))
        (snd K.op (A ⊗ J) ≫ snd A J) ≫ H)
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨Hc, ?_, ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
      have h0 : (K.op ◁ lift (𝟙 A) (SSet.const SSet.coherentIso.x₀)) ≫
          lift (lift (fst K.op (A ⊗ J)) (snd K.op (A ⊗ J) ≫ fst A J))
            (snd K.op (A ⊗ J) ≫ snd A J) =
          lift (𝟙 (K.op ⊗ A)) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.whiskerLeft_snd_assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_snd, SSet.comp_const]
      rw [h0, hH₀]
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
      have h1 : (K.op ◁ lift (𝟙 A) (SSet.const SSet.coherentIso.x₁)) ≫
          lift (lift (fst K.op (A ⊗ J)) (snd K.op (A ⊗ J) ≫ fst A J))
            (snd K.op (A ⊗ J) ≫ snd A J) =
          lift (𝟙 (K.op ⊗ A)) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.whiskerLeft_snd_assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_snd, SSet.comp_const]
      rw [h1, hH₁]
  -- Conclude by 2-out-of-3 across the duality square
  exact hHomRoute


/-- For any paired family `e : K ⟶ Fun_*(M, X)` and `eL : Kᵒᵖ ⟶ Fun^*(X, M)` witnessed
by `p : Kᵒᵖ ⟶ Paired X M`, postcomposition with `e` on `Fun_*(Y, M)` is a categorical
equivalence if and only if precomposition with `eL` on `Fun^*(M, Y)` is a categorical
equivalence. -/
theorem categoricalEquivalences_geometricPostcomposition_iff_algebraicPrecomposition
    {K X M Y : SSet.{u}} [X.Quasicategory] [M.Quasicategory] [Y.Quasicategory]
    (e : K ⟶ (geometricMorphisms M X : SSet.{u}))
    (eL : K.op ⟶ (algebraicMorphisms X M : SSet.{u}))
    (p : K.op ⟶ Paired X M)
    (hpL : p ≫ leftEndpoint X M = eL ≫ algebraicToFunLeft X M)
    (hpR : p ≫ rightEndpoint X M = SSet.opFunctor.map (e ≫ geometricToFunRight M X)) :
    SSet.categoricalEquivalences (geometricPostcomposition e Y) ↔
      SSet.categoricalEquivalences (algebraicPrecomposition eL Y) := by
  let : (algebraicMorphisms M Y : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory M Y
  let : (algebraicMorphisms X Y : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory X Y
  let : (geometricMorphisms Y M : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory Y M
  let : (geometricMorphisms Y X : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory Y X
  let : (geometricMorphisms Y M : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (geometricMorphisms Y X : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (functorSimplicialSet K.op (algebraicMorphisms X Y : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K.op (geometricMorphisms Y X : SSet.{u}).op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet K (geometricMorphisms Y X : SSet.{u})).op.Quasicategory :=
    HigherToposTheory.quasicategory_op
  -- Choose sections of `Paired M Y ⟶ FunLeft M Y` and `Paired X Y ⟶ FunLeft X Y`
  let B₁ := (⊥ : (FunLeft M Y : SSet.{u}).Subcomplex)
  obtain ⟨sMY, hsMY, -⟩ := TwistedAttachment.relativeComparison B₁.ι
    (Subcomplex.isInitialBot.to (Paired M Y)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨ΦMY, hΦMY, hEqΦMY, _⟩ := exists_algebraicToGeometricEquivalence_of_section sMY hsMY
  let B₂ := (⊥ : (FunLeft X Y : SSet.{u}).Subcomplex)
  obtain ⟨sXY, hsXY, -⟩ := TwistedAttachment.relativeComparison B₂.ι
    (Subcomplex.isInitialBot.to (Paired X Y)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨ΦXY, hΦXY, hEqΦXY, _⟩ := exists_algebraicToGeometricEquivalence_of_section sXY hsXY
  have hHomRoute := areHomotopic_geometricPostcomposition_algebraicPrecomposition e eL p hpL hpR
    sMY hsMY ΦMY hΦMY sXY hsXY ΦXY hΦXY
  let topRoute : (algebraicMorphisms M Y : SSet.{u}) ⟶
      functorSimplicialSet K.op (geometricMorphisms Y X : SSet.{u}).op :=
    algebraicPrecomposition eL Y ≫ (ihom K.op).map ΦXY
  let botRoute : (algebraicMorphisms M Y : SSet.{u}) ⟶
      functorSimplicialSet K.op (geometricMorphisms Y X : SSet.{u}).op :=
    ΦMY ≫ SSet.opFunctor.map (geometricPostcomposition e Y) ≫
      (functorSimplicialSetOpIso K (geometricMorphisms Y X : SSet.{u})).hom
  change AreHomotopic botRoute topRoute at hHomRoute
  have hIhomΦ : SSet.categoricalEquivalences ((ihom K.op).map ΦXY) :=
    hEqΦXY.ihom_map K.op
  have hIsoOp : SSet.categoricalEquivalences
      (functorSimplicialSetOpIso K (geometricMorphisms Y X : SSet.{u})).hom :=
    SSet.categoricalEquivalences.of_isIso _
  have hTop_iff : SSet.categoricalEquivalences topRoute ↔
      SSet.categoricalEquivalences (algebraicPrecomposition eL Y) := by
    constructor
    · intro h
      exact SSet.categoricalEquivalences.of_postcomp _ _ hIhomΦ h
    · intro h
      exact SSet.categoricalEquivalences.comp_mem _ _ h hIhomΦ
  have hBot_iff : SSet.categoricalEquivalences botRoute ↔
      SSet.categoricalEquivalences (geometricPostcomposition e Y) := by
    rw [← SSet.categoricalEquivalences_op_iff (geometricPostcomposition e Y)]
    constructor
    · intro h
      have h1 : SSet.categoricalEquivalences
          (SSet.opFunctor.map (geometricPostcomposition e Y) ≫
            (functorSimplicialSetOpIso K (geometricMorphisms Y X : SSet.{u})).hom) :=
        SSet.categoricalEquivalences.of_precomp ΦMY _ hEqΦMY h
      exact SSet.categoricalEquivalences.of_postcomp _ _ hIsoOp h1
    · intro h
      exact SSet.categoricalEquivalences.comp_mem _ _ hEqΦMY
        (SSet.categoricalEquivalences.comp_mem _ _ h hIsoOp)
  rw [← hBot_iff, ← hTop_iff]
  exact categoricalEquivalences_iff_of_areHomotopic hHomRoute


end

end HigherToposTheory
