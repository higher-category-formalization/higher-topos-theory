module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
public import HigherToposTheory.Chapter7.SpacesOverBaseModel

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.RealizationCompactlyGenerated
import HigherToposTheory.Chapter1.RealizationHausdorff
import HigherToposTheory.Chapter1.RealizedOpenCells
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter1.RealizedStandardProducts
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RealizedCoveringNerve
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import all HigherToposTheory.Chapter7.SpacesOverBaseModel
import HigherToposTheory.Chapter7.ConstantSimplicialPresheaves
import HigherToposTheory.Chapter7.RelativeSingularToposEquivalence
import HigherToposTheory.Chapter7.SimplicialPresheafCellularModel
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.Topology.PartitionOfUnity

/-!
# Relative singular realization as sheafification on paracompact spaces

Formalization of **HTT Lemma 7.1.4.2** and **HTT Theorem 7.1.4.3**
([April 9, 2017, PDF pp. 718–721](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=718),
printed pp. 700–703).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty Opposite SSet
open TopologicalSpace Convexity HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

set_option autoImplicit false

namespace HigherToposTheory.RelativeSingularSheafification

noncomputable section

section KanCylinderLifting

open CartesianMonoidalCategory (fst)

private theorem hornOne_obj_val {i : Fin 2} {d : SimplexCategoryᵒᵖ}
    (s : (Λ[1, i] : SSet.{u}).obj d) (j : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom s.1 j = i := by
  rcases d with ⟨⟨n⟩⟩
  have hmem : ¬ Set.range (stdSimplex.asOrderHom s.1 : Fin (n + 1) → Fin 2) ∪ {i} = Set.univ := by
    simpa [SSet.horn, SSet.mem_horn_iff] using s.property
  have hother : (if i = 0 then (1 : Fin 2) else 0) ∉
      Set.range (stdSimplex.asOrderHom s.1 : Fin (n + 1) → Fin 2) := by
    intro hrange
    apply hmem
    ext k
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases i <;> fin_cases k
    · exact Or.inr rfl
    · exact Or.inl hrange
    · exact Or.inl hrange
    · exact Or.inr rfl
  have hne : stdSimplex.asOrderHom s.1 j ≠ (if i = 0 then (1 : Fin 2) else 0) :=
    fun h ↦ hother ⟨j, h⟩
  fin_cases i
  · have hlt : (stdSimplex.asOrderHom s.1 j).val < 2 := (stdSimplex.asOrderHom s.1 j).isLt
    have hne' : (stdSimplex.asOrderHom s.1 j).val ≠ 1 := fun h ↦ hne (Fin.ext h)
    apply Fin.ext
    change (stdSimplex.asOrderHom s.1 j).val = 0
    omega
  · have hlt : (stdSimplex.asOrderHom s.1 j).val < 2 := (stdSimplex.asOrderHom s.1 j).isLt
    have hne' : (stdSimplex.asOrderHom s.1 j).val ≠ 0 := fun h ↦ hne (Fin.ext h)
    apply Fin.ext
    change (stdSimplex.asOrderHom s.1 j).val = 1
    omega

private def hornOneSimplex (i : Fin 2) (d : SimplexCategoryᵒᵖ) :
    (Λ[1, i] : SSet.{u}).obj d :=
  ⟨stdSimplex.objMk (OrderHom.const _ i), by
    rcases d with ⟨⟨n⟩⟩
    rw [SSet.mem_horn_iff]
    intro h
    let k : Fin 2 := if i = 0 then 1 else 0
    have hk := (Set.ext_iff.1 h k).2 trivial
    rcases hk with ⟨j, hj⟩ | hj
    · fin_cases i
      · change (0 : Fin 2) = 1 at hj; exact absurd hj (by decide)
      · change (1 : Fin 2) = 0 at hj; exact absurd hj (by decide)
    · fin_cases i <;> simp [k] at hj⟩

private theorem ι₀_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₀ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₀ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a; rfl

private theorem ι₁_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₁ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₁ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a; rfl

private def tensorHornOneIso (X : SSet.{u}) (i : Fin 2) :
    X ⊗ (Λ[1, i] : SSet.{u}) ≅ X where
  hom :=
    { app d := ↾fun z ↦ z.1
      naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl }
  inv :=
    { app d := ↾fun x ↦ (x, hornOneSimplex i d)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro x
        apply Prod.ext
        · rfl
        · apply Subtype.ext; apply stdSimplex.ext; intro _; rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x, s⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext; apply stdSimplex.ext; intro j
      exact (hornOne_obj_val s j).symm
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl

private theorem tensorHornOneIso_inv_comp_whiskerLeft (X : SSet.{u}) (i : Fin 2) :
    (tensorHornOneIso X i).inv ≫ (X ◁ Λ[1, i].ι) =
      if i = 0 then SSet.ι₀ else SSet.ι₁ := by
  apply NatTrans.ext; funext d; rcases d with ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext; intro x
  apply Prod.ext
  · fin_cases i <;> rfl
  · apply stdSimplex.ext; intro j
    fin_cases i
    · change (0 : Fin 2) = (stdSimplex.objEquiv ((SSet.ι₀.app (op ⦋m⦌) x).2)).toOrderHom j
      exact (SSet.ι₀_app_snd_apply x j).symm
    · change (1 : Fin 2) = (stdSimplex.objEquiv ((SSet.ι₁.app (op ⦋m⦌) x).2)).toOrderHom j
      exact (SSet.ι₁_app_snd_apply x j).symm

private theorem exists_cylinder_lift_of_fibration {E B : SSet.{u}} (q : E ⟶ B) [Fibration q]
    {X : SSet.{u}} (S : X.Subcomplex) (i : Fin 2)
    (H_end : X ⟶ E) (H_side : (S : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E)
    (G : X ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hEndSide : (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ H_side = S.ι ≫ H_end)
    (hEndG : (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ G = H_end ≫ q)
    (hSideG : (S.ι ▷ (Δ[1] : SSet.{u})) ≫ G = H_side ≫ q) :
    ∃ K : X ⊗ (Δ[1] : SSet.{u}) ⟶ E,
      K ≫ q = G ∧
      (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ K = H_end ∧
      (S.ι ▷ (Δ[1] : SSet.{u})) ≫ K = H_side := by
  let U : (X ⊗ (Δ[1] : SSet.{u})).Subcomplex := S.unionProd Λ[1, i]
  have hPush := Subcomplex.unionProd.isPushout S Λ[1, i]
  have hComm : (S.ι ▷ (Λ[1, i] : SSet.{u})) ≫ ((tensorHornOneIso X i).hom ≫ H_end) =
      ((S : SSet.{u}) ◁ Λ[1, i].ι) ≫ H_side := by
    have hNat : (S.ι ▷ (Λ[1, i] : SSet.{u})) ≫ (tensorHornOneIso X i).hom =
        (tensorHornOneIso (S : SSet.{u}) i).hom ≫ S.ι := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, _⟩; rfl
    rw [← Category.assoc, hNat, Category.assoc, ← hEndSide, ← Category.assoc,
      ← tensorHornOneIso_inv_comp_whiskerLeft (S : SSet.{u}) i, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  let topMap : (U : SSet.{u}) ⟶ E :=
    hPush.desc ((tensorHornOneIso X i).hom ≫ H_end) H_side hComm
  have hTop1 : Subcomplex.unionProd.ι₁ S Λ[1, i] ≫ topMap = (tensorHornOneIso X i).hom ≫ H_end :=
    hPush.inl_desc _ _ _
  have hTop2 : Subcomplex.unionProd.ι₂ S Λ[1, i] ≫ topMap = H_side :=
    hPush.inr_desc _ _ _
  have hSq : CommSq topMap U.ι q G := ⟨by
    apply hPush.hom_ext
    · rw [← Category.assoc, hTop1, Category.assoc, ← hEndG,
        ← tensorHornOneIso_inv_comp_whiskerLeft X i, ← Category.assoc, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [← Category.assoc, hTop2, ← hSideG, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]⟩
  have hAnod : anodyneExtensions U.ι :=
    SSet.anodyneExtensions_unionProd_ι S Λ[1, i] (SSet.anodyneExtensions.horn_ι i)
  have : HasLiftingProperty U.ι q := hAnod q (HomotopicalAlgebra.mem_fibrations q)
  obtain ⟨fill⟩ := (HasLiftingProperty.sq_hasLift hSq).exists_lift
  refine ⟨fill.l, fill.fac_right, ?_, ?_⟩
  · rw [← tensorHornOneIso_inv_comp_whiskerLeft X i, Category.assoc,
      ← Subcomplex.unionProd.ι₁_ι S Λ[1, i], Category.assoc, fill.fac_left,
      hTop1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  · rw [← Subcomplex.unionProd.ι₂_ι S Λ[1, i], Category.assoc, fill.fac_left, hTop2]

/-- Local cylinder-lifting criterion for Kan–Quillen weak equivalences between Kan complexes.
Every boundary-lifting problem `(f : ∂Δ[n] ⟶ A, g : Δ[n] ⟶ B)` may be solved after passing
along a problem-dependent comparison square `(r₁, r₂, p')` whose horizontal legs `r₁, r₂` are
Kan–Quillen weak equivalences between Kan complexes. -/
theorem simplicialGeometricWeakEquivalences_of_local_cylinder_lifting
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (p : A ⟶ B)
    (h : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ A) (g : (Δ[n] : SSet.{u}) ⟶ B),
      f ≫ p = ∂Δ[n].ι ≫ g →
      ∃ (A' B' : SSet.{u}) (_ : A'.KanComplex) (_ : B'.KanComplex)
        (r₁ : A ⟶ A') (r₂ : B ⟶ B') (p' : A' ⟶ B'),
        p ≫ r₂ = r₁ ≫ p' ∧
        simplicialGeometricWeakEquivalences r₁ ∧
        simplicialGeometricWeakEquivalences r₂ ∧
        ∃ (H_top : (Δ[n] : SSet.{u}) ⟶ A')
          (H_side : (∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A')
          (G : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B'),
          SSet.ι₀ ≫ H_side = f ≫ r₁ ∧
          SSet.ι₁ ≫ H_side = ∂Δ[n].ι ≫ H_top ∧
          SSet.ι₀ ≫ G = g ≫ r₂ ∧
          SSet.ι₁ ≫ G = H_top ≫ p' ∧
          (∂Δ[n].ι ▷ (Δ[1] : SSet.{u})) ≫ G = H_side ≫ p') :
    simplicialGeometricWeakEquivalences p := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let fac := factorizationData J.rlp.llp J.rlp p
  let E : SSet.{u} := fac.Z
  let i : A ⟶ E := fac.i
  let q : E ⟶ B := fac.p
  have hfac : i ≫ q = p := fac.fac
  have hi : anodyneExtensions i := fac.hi
  have : Fibration q := (SSet.modelCategoryQuillen.fibration_iff q).2 fac.hp
  have : E.KanComplex := isFibrant_of_fibration q
  have hi_weq : simplicialGeometricWeakEquivalences i :=
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences i).1 hi).2
  suffices hq : simplicialGeometricWeakEquivalences q by
    rw [← hfac]
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 (by
      rw [Functor.map_comp]
      have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i).1 hi_weq
      have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map q).1 hq
      infer_instance)
  rw [← rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration q,
    SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f_E g} sq => ?_⟩
  -- Step 1: Deform `f_E : ∂Δ[n] ⟶ E` into `A` using the relative deformation retraction of `i`.
  obtain ⟨r, hr, K_def, hK₀, hK₁, _⟩ :=
    exists_relativeDeformationRetraction_of_anodyne i hi
  -- Extend `g` at `t = 1` and `(f_E ▷ Δ[1]) ≫ K_def ≫ q` along `∂Δ[n] × Δ[1]` to `M : Δ[n] × Δ[1] ⟶ B`.
  let sideE : (∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E :=
    (f_E ▷ (Δ[1] : SSet.{u})) ≫ K_def
  have hSideE₁ : SSet.ι₁ ≫ sideE = f_E := by
    dsimp [sideE]
    rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, hK₁, Category.comp_id]
  have hSideE₀ : SSet.ι₀ ≫ sideE = (f_E ≫ r) ≫ i := by
    dsimp [sideE]
    rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, hK₀, Category.assoc]
  obtain ⟨M, _, hM₁, hMside⟩ :=
    exists_cylinder_lift_of_fibration (terminal.from B) (∂Δ[n]) 1
      g (sideE ≫ q) (terminal.from _)
      (by
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        rw [← Category.assoc, hSideE₁, sq.w])
      (terminalIsTerminal.hom_ext _ _)
      (terminalIsTerminal.hom_ext _ _)
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hM₁
  let g₀ : (Δ[n] : SSet.{u}) ⟶ B := SSet.ι₀ ≫ M
  have hg₀_sq : (f_E ≫ r) ≫ p = ∂Δ[n].ι ≫ g₀ := by
    dsimp [g₀]
    rw [← hfac, ← Category.assoc, ← hSideE₀, Category.assoc, ← hMside,
      ← Category.assoc, ι₀_whiskerRight, Category.assoc]
  -- Step 2: Apply the local cylinder-lifting hypothesis `h` to `(f_E ≫ r, g₀)`.
  obtain ⟨A', B', hA', hB', r₁, r₂, p', hp', hr₁, hr₂, H_top, H_side, G,
    hH₀, hH₁, hG₀, hG₁, hGside⟩ := h n (f_E ≫ r) g₀ hg₀_sq
  have := hA'
  have := hB'
  -- Factor `p' = i' ≫ q'` with `i'` anodyne and `q'` a Kan fibration.
  let fac' := factorizationData J.rlp.llp J.rlp p'
  let E' : SSet.{u} := fac'.Z
  let i' : A' ⟶ E' := fac'.i
  let q' : E' ⟶ B' := fac'.p
  have hfac' : i' ≫ q' = p' := fac'.fac
  have hi' : anodyneExtensions i' := fac'.hi
  have : Fibration q' := (SSet.modelCategoryQuillen.fibration_iff q').2 fac'.hp
  have : E'.KanComplex := isFibrant_of_fibration q'
  -- Lift `r₁ ≫ i'` along the anodyne map `i` against the Kan fibration `q'` to obtain `r_E : E ⟶ E'`.
  have hSqR : CommSq (r₁ ≫ i') i q' (q ≫ r₂) := ⟨by
    rw [Category.assoc, hfac', ← hp', ← Category.assoc, hfac]⟩
  have : HasLiftingProperty i q' := hi q' (HomotopicalAlgebra.mem_fibrations q')
  obtain ⟨fillR⟩ := (HasLiftingProperty.sq_hasLift hSqR).exists_lift
  let r_E : E ⟶ E' := fillR.l
  have hrE_left : i ≫ r_E = r₁ ≫ i' := fillR.fac_left
  have hrE_right : r_E ≫ q' = q ≫ r₂ := fillR.fac_right
  -- Step 3: Lift `G : Δ[n] × Δ[1] ⟶ B'` along `q'` from `(H_top ≫ i', H_side ≫ i')`.
  obtain ⟨Gtilde', hGtilde'_q', hGtilde'_1, hGtilde'_side⟩ :=
    exists_cylinder_lift_of_fibration q' (∂Δ[n]) 1
      (H_top ≫ i') (H_side ≫ i') G
      (by
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        rw [← Category.assoc, hH₁, Category.assoc])
      (by
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        rw [Category.assoc, hfac', hG₁])
      (by rw [Category.assoc, hfac', hGside])
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hGtilde'_1
  let L₀' : (Δ[n] : SSet.{u}) ⟶ E' := SSet.ι₀ ≫ Gtilde'
  have hL₀'_q' : L₀' ≫ q' = g₀ ≫ r₂ := by
    dsimp [L₀']; rw [Category.assoc, hGtilde'_q', hG₀]
  have hL₀'_bd : ∂Δ[n].ι ≫ L₀' = (f_E ≫ r) ≫ i ≫ r_E := by
    dsimp [L₀']
    rw [← Category.assoc, ← ι₀_whiskerRight, Category.assoc, hGtilde'_side,
      ← Category.assoc, hH₀, Category.assoc, ← hrE_left, Category.assoc]
  -- Now transport `L₀'` along `M ≫ r₂` from `t = 0` to `t = 1` using `sideE ≫ r_E`.
  obtain ⟨Mtilde', hMtilde'_q', hMtilde'_0, hMtilde'_side⟩ :=
    exists_cylinder_lift_of_fibration q' (∂Δ[n]) 0
      L₀' (sideE ≫ r_E) (M ≫ r₂)
      (by
        simp only [↓reduceIte]
        rw [← Category.assoc, hSideE₀, Category.assoc, hL₀'_bd])
      (by
        simp only [↓reduceIte]
        rw [← Category.assoc, hL₀'_q'])
      (by
        rw [← Category.assoc, hMside, Category.assoc, ← hrE_right, ← Category.assoc])
  simp only [↓reduceIte] at hMtilde'_0
  let L' : (Δ[n] : SSet.{u}) ⟶ E' := SSet.ι₁ ≫ Mtilde'
  have hL'_q' : L' ≫ q' = g ≫ r₂ := by
    dsimp [L']; rw [Category.assoc, hMtilde'_q', ← Category.assoc, hM₁]
  have hL'_bd : ∂Δ[n].ι ≫ L' = f_E ≫ r_E := by
    dsimp [L']
    rw [← Category.assoc, ← ι₁_whiskerRight, Category.assoc, hMtilde'_side,
      ← Category.assoc, hSideE₁]
  -- Step 4: Form the pullback `P = B ×_{B'} E'` of `q'` along `r₂` and pull `L'` back to `P`.
  let P : SSet.{u} := pullback r₂ q'
  let q_P : P ⟶ B := pullback.fst r₂ q'
  let p_P : P ⟶ E' := pullback.snd r₂ q'
  have : Fibration q_P := by
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    exact J.rlp.of_isPullback (IsPullback.of_hasPullback r₂ q').flip
      ((SSet.modelCategoryQuillen.fibration_iff q').1 inferInstance)
  have : P.KanComplex := isFibrant_of_fibration q_P
  let θ : E ⟶ P := pullback.lift q r_E hrE_right.symm
  have hθ_q : θ ≫ q_P = q := pullback.lift_fst _ _ _
  have hθ_p : θ ≫ p_P = r_E := pullback.lift_snd _ _ _
  let L_P : (Δ[n] : SSet.{u}) ⟶ P := pullback.lift g L' hL'_q'.symm
  have hLP_q : L_P ≫ q_P = g := pullback.lift_fst _ _ _
  have hLP_bd : ∂Δ[n].ι ≫ L_P = f_E ≫ θ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hLP_q, Category.assoc, hθ_q, sq.w]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hθ_p, hL'_bd]
  -- Step 5: Show `θ : E ⟶ P` is a weak equivalence.
  have hr₂_hinv : HasSimplicialHomotopyInverse r₂ :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan r₂).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map r₂).1 hr₂)
  have hpP_hinv : HasSimplicialHomotopyInverse p_P :=
    hasSimplicialHomotopyInverse_pullback_snd_of_fibration r₂ q' hr₂_hinv
  have hpP_weq : simplicialGeometricWeakEquivalences p_P :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map p_P).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan p_P).2 hpP_hinv)
  have hi'_weq : simplicialGeometricWeakEquivalences i' :=
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences i').1 hi').2
  have hrE_weq : simplicialGeometricWeakEquivalences r_E := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i).1 hi_weq
    have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map r₁).1 hr₁
    have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i').1 hi'_weq
    have : IsIso (toKanHomotopyCategory.map i ≫ toKanHomotopyCategory.map r_E) := by
      rw [← Functor.map_comp, hrE_left, Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map i) _
  have hθ_weq : simplicialGeometricWeakEquivalences θ := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map p_P).1 hpP_weq
    have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map r_E).1 hrE_weq
    have : IsIso (toKanHomotopyCategory.map θ ≫ toKanHomotopyCategory.map p_P) := by
      rw [← Functor.map_comp, hθ_p]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map p_P)
  -- Step 6: Construct a fiberwise homotopy inverse `ψ : P ⟶ E` over `B` and fiberwise homotopy `H_E`.
  let facθ := factorizationData J.rlp.llp J.rlp θ
  let Mθ : SSet.{u} := facθ.Z
  let jθ : E ⟶ Mθ := facθ.i
  let tθ : Mθ ⟶ P := facθ.p
  have hfacθ : jθ ≫ tθ = θ := facθ.fac
  have hjθ : anodyneExtensions jθ := facθ.hi
  have : Fibration tθ := (SSet.modelCategoryQuillen.fibration_iff tθ).2 facθ.hp
  have htθ_weq : simplicialGeometricWeakEquivalences tθ := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have hjθ_weq := ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences jθ).1 hjθ).2
    have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map jθ).1 hjθ_weq
    have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map θ).1 hθ_weq
    have : IsIso (toKanHomotopyCategory.map jθ ≫ toKanHomotopyCategory.map tθ) := by
      rw [← Functor.map_comp, hfacθ]
      infer_instance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map jθ) _
  have htθ_rlp : (monomorphisms SSet.{u}).rlp tθ :=
    (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration tθ).2 htθ_weq
  -- Section `σ : P ⟶ Mθ` of the trivial Kan fibration `tθ`.
  have : HasLiftingProperty (⊥ : P.Subcomplex).ι tθ :=
    htθ_rlp _ (monomorphisms.infer_property _)
  have hSqσ : CommSq (Subcomplex.isInitialBot.to Mθ) (⊥ : P.Subcomplex).ι tθ (𝟙 P) :=
    ⟨Subsingleton.elim _ _⟩
  obtain ⟨fillσ⟩ := (HasLiftingProperty.sq_hasLift hSqσ).exists_lift
  let σ : P ⟶ Mθ := fillσ.l
  have hσ : σ ≫ tθ = 𝟙 P := fillσ.fac_right
  -- Retraction `ρ : Mθ ⟶ E` over `B` of the anodyne map `jθ`.
  have : HasLiftingProperty jθ q := hjθ q (HomotopicalAlgebra.mem_fibrations q)
  have hSqρ : CommSq (𝟙 E) jθ q (tθ ≫ q_P) := ⟨by
    rw [Category.id_comp, ← Category.assoc, hfacθ, hθ_q]⟩
  obtain ⟨fillρ⟩ := (HasLiftingProperty.sq_hasLift hSqρ).exists_lift
  let ρ : Mθ ⟶ E := fillρ.l
  have hρ_left : jθ ≫ ρ = 𝟙 E := fillρ.fac_left
  have hρ_right : ρ ≫ q = tθ ≫ q_P := fillρ.fac_right
  -- Fiberwise homotopy `H_M : Mθ × Δ[1] ⟶ Mθ` over `P` from `𝟙` to `tθ ≫ σ`.
  let endMap : Mθ ⊗ (∂Δ[1] : SSet.{u}) ⟶ Mθ :=
    { app d := ↾fun z ↦
        if (stdSimplex.asOrderHom z.2.1) 0 = 0 then z.1 else (tθ ≫ σ).app d z.1
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, s⟩
        have hs_const : ∀ j, stdSimplex.asOrderHom s.1 j = stdSimplex.asOrderHom s.1 0 := by
          rcases d with ⟨⟨m⟩⟩
          intro j
          obtain ⟨v, hv⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.property
          have h1 : stdSimplex.asOrderHom s.1 j ≠ v := fun h ↦ hv ⟨j, h⟩
          have h0 : stdSimplex.asOrderHom s.1 0 ≠ v := fun h ↦ hv ⟨0, h⟩
          have hjlt := (stdSimplex.asOrderHom s.1 j).isLt
          have h0lt := (stdSimplex.asOrderHom s.1 0).isLt
          fin_cases v
          · have hjne : (stdSimplex.asOrderHom s.1 j).val ≠ 0 := fun h ↦ h1 (Fin.ext h)
            have h0ne : (stdSimplex.asOrderHom s.1 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
            exact Fin.ext (by omega)
          · have hjne : (stdSimplex.asOrderHom s.1 j).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
            have h0ne : (stdSimplex.asOrderHom s.1 0).val ≠ 1 := fun h ↦ h0 (Fin.ext h)
            exact Fin.ext (by omega)
        have hkeq : stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map k s).1) 0 =
            stdSimplex.asOrderHom s.1 0 := hs_const _
        change (if stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map k s).1) 0 = 0 then _ else _) =
          Mθ.map k (if stdSimplex.asOrderHom s.1 0 = 0 then _ else _)
        rw [hkeq]
        split
        · rfl
        · exact ConcreteCategory.congr_hom ((tθ ≫ σ).naturality k) a }
  have hSqHM : CommSq endMap (Mθ ◁ ∂Δ[1].ι) tθ (fst Mθ (Δ[1] : SSet.{u}) ≫ tθ) := ⟨by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, s⟩
    change tθ.app d (if (stdSimplex.asOrderHom s.1) 0 = 0 then a else (tθ ≫ σ).app d a) = tθ.app d a
    split
    · rfl
    · exact ConcreteCategory.congr_hom (congrArg (fun ξ : Mθ ⟶ P ↦ ξ.app d)
        (show (tθ ≫ σ) ≫ tθ = tθ by rw [Category.assoc, hσ, Category.comp_id])) a⟩
  have : Mono (Mθ ◁ ∂Δ[1].ι) := by
    have : ∀ d, Mono ((Mθ ◁ ∂Δ[1].ι).app d) := fun d ↦ by
      rw [mono_iff_injective]
      rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h
      change (a₁, s₁.1) = (a₂, s₂.1) at h
      exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
    exact NatTrans.mono_of_mono_app _
  have : HasLiftingProperty (Mθ ◁ ∂Δ[1].ι) tθ :=
    htθ_rlp _ (monomorphisms.infer_property _)
  obtain ⟨fillHM⟩ := (HasLiftingProperty.sq_hasLift hSqHM).exists_lift
  let H_M : Mθ ⊗ (Δ[1] : SSet.{u}) ⟶ Mθ := fillHM.l
  have hHM_over : H_M ≫ tθ = fst Mθ (Δ[1] : SSet.{u}) ≫ tθ := fillHM.fac_right
  have hHM₀ : SSet.ι₀ ≫ H_M = 𝟙 Mθ := by
    apply NatTrans.ext; funext d; rcases d with ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro a
    let s₀ : (∂Δ[1] : SSet.{u}).obj (op ⦋m⦌) :=
      ⟨(SSet.ι₀.app (op ⦋m⦌) a).2, by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨1, ?_⟩
        rintro ⟨j, hj⟩
        have h0 := SSet.ι₀_app_snd_apply a j
        change stdSimplex.asOrderHom (SSet.ι₀.app (op ⦋m⦌) a).2 j = 0 at h0
        change stdSimplex.asOrderHom (SSet.ι₀.app (op ⦋m⦌) a).2 j = 1 at hj
        rw [h0] at hj; exact absurd hj (by decide)⟩
    let x₀ : (Mθ ⊗ (∂Δ[1] : SSet.{u})).obj (op ⦋m⦌) := (a, s₀)
    have hfacL := congrArg (fun f : (Mθ ⊗ (∂Δ[1] : SSet.{u})).obj (op ⦋m⦌) ⟶ Mθ.obj (op ⦋m⦌) ↦ f x₀)
      (NatTrans.congr_app fillHM.fac_left (op ⦋m⦌))
    have h0 : stdSimplex.asOrderHom s₀.1 0 = 0 := SSet.ι₀_app_snd_apply a 0
    change H_M.app (op ⦋m⦌) (a, s₀.1) =
      if stdSimplex.asOrderHom s₀.1 0 = 0 then a else (tθ ≫ σ).app (op ⦋m⦌) a at hfacL
    change H_M.app (op ⦋m⦌) (SSet.ι₀.app (op ⦋m⦌) a) = a
    rw [show SSet.ι₀.app (op ⦋m⦌) a = (a, s₀.1) from rfl, hfacL]
    simp [h0]
  have hHM₁ : SSet.ι₁ ≫ H_M = tθ ≫ σ := by
    apply NatTrans.ext; funext d; rcases d with ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro a
    let s₁ : (∂Δ[1] : SSet.{u}).obj (op ⦋m⦌) :=
      ⟨(SSet.ι₁.app (op ⦋m⦌) a).2, by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨0, ?_⟩
        rintro ⟨j, hj⟩
        have h1 := SSet.ι₁_app_snd_apply a j
        change stdSimplex.asOrderHom (SSet.ι₁.app (op ⦋m⦌) a).2 j = 1 at h1
        change stdSimplex.asOrderHom (SSet.ι₁.app (op ⦋m⦌) a).2 j = 0 at hj
        rw [h1] at hj; exact absurd hj (by decide)⟩
    let x₁ : (Mθ ⊗ (∂Δ[1] : SSet.{u})).obj (op ⦋m⦌) := (a, s₁)
    have hfacL := congrArg (fun f : (Mθ ⊗ (∂Δ[1] : SSet.{u})).obj (op ⦋m⦌) ⟶ Mθ.obj (op ⦋m⦌) ↦ f x₁)
      (NatTrans.congr_app fillHM.fac_left (op ⦋m⦌))
    have h1 : stdSimplex.asOrderHom s₁.1 0 = 1 := SSet.ι₁_app_snd_apply a 0
    change H_M.app (op ⦋m⦌) (a, s₁.1) =
      if stdSimplex.asOrderHom s₁.1 0 = 0 then a else (tθ ≫ σ).app (op ⦋m⦌) a at hfacL
    change H_M.app (op ⦋m⦌) (SSet.ι₁.app (op ⦋m⦌) a) = (tθ ≫ σ).app (op ⦋m⦌) a
    rw [show SSet.ι₁.app (op ⦋m⦌) a = (a, s₁.1) from rfl, hfacL]
    simp [h1]
  let ψ : P ⟶ E := σ ≫ ρ
  have hψ_q : ψ ≫ q = q_P := by
    dsimp [ψ]; rw [Category.assoc, hρ_right, ← Category.assoc, hσ, Category.id_comp]
  let H_E : E ⊗ (Δ[1] : SSet.{u}) ⟶ E :=
    (jθ ▷ (Δ[1] : SSet.{u})) ≫ H_M ≫ ρ
  have hHE₀ : SSet.ι₀ ≫ H_E = 𝟙 E := by
    dsimp [H_E]
    rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, ← Category.assoc SSet.ι₀,
      hHM₀, Category.id_comp, hρ_left]
  have hHE₁ : SSet.ι₁ ≫ H_E = θ ≫ ψ := by
    dsimp [H_E, ψ]
    rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, ← Category.assoc SSet.ι₁,
      hHM₁, ← Category.assoc jθ, ← Category.assoc jθ, hfacθ, Category.assoc]
  have hHE_q : H_E ≫ q = fst E (Δ[1] : SSet.{u}) ≫ q := by
    dsimp [H_E]
    rw [Category.assoc, Category.assoc, hρ_right, ← Category.assoc H_M,
      hHM_over, Category.assoc, ← Category.assoc (jθ ▷ _),
      CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, ← Category.assoc jθ,
      hfacθ, hθ_q]
  -- Step 7: Lift the constant homotopy `fst Δ[n] Δ[1] ≫ g` along `q` from `(L_P ≫ ψ, (f_E ▷ Δ[1]) ≫ H_E)`.
  obtain ⟨K_fin, hKfin_q, hKfin_1, hKfin_side⟩ :=
    exists_cylinder_lift_of_fibration q (∂Δ[n]) 1
      (L_P ≫ ψ) ((f_E ▷ (Δ[1] : SSet.{u})) ≫ H_E) (fst (Δ[n] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ g)
      (by
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, hHE₁,
          ← Category.assoc, ← hLP_bd, Category.assoc])
      (by
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, Category.assoc, hψ_q, hLP_q])
      (by
        rw [Category.assoc, hHE_q, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc,
          sq.w, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc])
  refine ⟨⟨SSet.ι₀ ≫ K_fin, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← ι₀_whiskerRight, Category.assoc, hKfin_side,
      ← Category.assoc, ι₀_whiskerRight, Category.assoc, hHE₀, Category.comp_id]
  · rw [Category.assoc, hKfin_q, ← Category.assoc, SSet.ι₀_fst, Category.id_comp]

end KanCylinderLifting

section CellularRealizationGeometry

open scoped Topology unitInterval

private theorem isQuotientMap_prod_left {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] [LocallyCompactSpace γ]
    {f : α → β} (hf : Topology.IsQuotientMap f) :
    Topology.IsQuotientMap (fun p : α × γ ↦ (f p.1, p.2)) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun U ↦ ?_⟩,
    fun ⟨b, c⟩ ↦ let ⟨a, ha⟩ := hf.surjective b; ⟨(a, c), Prod.ext ha rfl⟩⟩
  constructor
  · intro hU
    exact hU.preimage (hf.continuous.prodMap continuous_id)
  · intro hpre
    let instProd : TopologicalSpace (β × γ) := inferInstance
    let τ : TopologicalSpace (β × γ) :=
      TopologicalSpace.coinduced (fun p : α × γ ↦ (f p.1, p.2)) inferInstance
    have hid : @Continuous (β × γ) (β × γ) instProd τ id :=
      @Topology.IsQuotientMap.continuous_lift_prod_left _ _ _ (β × γ) _ _ _ τ _ _ hf id
        continuous_coinduced_rng
    exact @Continuous.isOpen_preimage (β × γ) (β × γ) instProd τ id hid U hpre

private theorem isQuotientMap_restrictPreimage_of_isOpen {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsQuotientMap f)
    {Ω : Set β} (hΩ : IsOpen Ω) :
    Topology.IsQuotientMap (fun p : f ⁻¹' Ω ↦ (⟨f p.1, p.2⟩ : Ω)) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun U ↦ ?_⟩,
    fun ⟨b, hb⟩ ↦ let ⟨a, ha⟩ := hf.surjective b; ⟨⟨a, by simpa [ha] using hb⟩, Subtype.ext ha⟩⟩
  constructor
  · intro hU
    exact hU.preimage ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
  · intro hpre
    change IsOpen ((fun p : f ⁻¹' Ω ↦ (⟨f p.1, p.2⟩ : Ω)) ⁻¹' U) at hpre
    rw [isOpen_induced_iff] at hpre
    obtain ⟨W, hW, hWeq⟩ := hpre
    have hImg : IsOpen (Subtype.val '' U : Set β) := by
      rw [← hf.isOpen_preimage]
      have hEq : f ⁻¹' (Subtype.val '' U) = W ∩ (f ⁻¹' Ω) := by
        ext a
        constructor
        · rintro ⟨⟨b, hb⟩, hbU, hfab⟩
          subst hfab
          have haU : (⟨a, hb⟩ : f ⁻¹' Ω) ∈ (fun p : f ⁻¹' Ω ↦ (⟨f p.1, p.2⟩ : Ω)) ⁻¹' U := hbU
          rw [← hWeq] at haU
          exact ⟨haU, hb⟩
        · rintro ⟨haW, haΩ⟩
          have haU : (⟨a, haΩ⟩ : f ⁻¹' Ω) ∈ (fun p : f ⁻¹' Ω ↦ (⟨f p.1, p.2⟩ : Ω)) ⁻¹' U := by
            rw [← hWeq]; exact haW
          exact ⟨⟨f a, haΩ⟩, haU, rfl⟩
      rw [hEq]
      exact hW.inter (hΩ.preimage hf.continuous)
    exact isOpen_induced_iff.2 ⟨Subtype.val '' U, hImg, by ext ⟨b, hb⟩; simp⟩

private theorem mapDomain_apply_eq_sum {α β : Type*} [DecidableEq β]
    (f : α → β) (x : α →₀ ℝ) (w : β) :
    Finsupp.mapDomain f x w = x.sum (fun a b ↦ if f a = w then b else 0) := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finsupp.sum_congr fun a _ ↦ Finsupp.single_apply

section SubOrderedSimplexSpace

variable {X : TopCat.{u}} {B : Set (Opens X)} {V : Type u} [LinearOrder V]
variable {F : Bᵒᵖ ⥤ SSet.{u}} (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V))

/-- Vertices of a simplex of `F(W)` via the monomorphism `ι : F ⟶ const (orderedSimplex V)`. -/
private def cellVertices {W : B} {n : SimplexCategory} (a : (F.obj (op W)).obj (op n)) :
    Fin (n.len + 1) →o V :=
  orderedSimplexEquiv n ((ι.app (op W)).app (op n) a)

private theorem cellVertices_restrict {W₁ W₂ : B} (f : W₁ ⟶ W₂) {n : SimplexCategory}
    (a : (F.obj (op W₂)).obj (op n)) :
    cellVertices ι ((F.map f.op).app (op n) a) = cellVertices ι a := by
  dsimp [cellVertices]
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ι.naturality f.op) (op n)) a
  exact congrArg (orderedSimplexEquiv n) h

private theorem cellVertices_map {W : B} {m n : SimplexCategory} (f : m ⟶ n)
    (a : (F.obj (op W)).obj (op n)) :
    cellVertices ι ((F.obj (op W)).map f.op a) = (cellVertices ι a).comp f.toOrderHom := by
  dsimp [cellVertices]
  have h := ConcreteCategory.congr_hom ((ι.app (op W)).naturality f.op) a
  exact (congrArg (orderedSimplexEquiv m) h).trans rfl

/-- Barycentric weights of a point in `RelativeRealization.Space F` induced by
`ι : F ⟶ const (orderedSimplex V)`. -/
private def relWeights : RelativeRealization.Space F → StdSimplex ℝ V :=
  Quot.lift (fun z : RelativeRealization.Cells F ↦ z.2.2.map (cellVertices ι z.1.2.2)) (by
    rintro _ _ (⟨f, n, a, x, t⟩ | ⟨W, f, a, x, t⟩)
    · change t.map (cellVertices ι ((F.map f.op).app (op n) a)) = t.map (cellVertices ι a)
      rw [cellVertices_restrict]
    · change t.map (cellVertices ι ((F.obj (op W)).map f.op a)) =
        (t.map f.toOrderHom).map (cellVertices ι a)
      rw [cellVertices_map, StdSimplex.map_map]
      rfl)

@[simp]
private theorem relWeights_ι (W : B) (n : SimplexCategory) (a : (F.obj (op W)).obj (op n))
    (z : (W.1 : Opens X) × StdSimplex ℝ (Fin (n.len + 1))) :
    relWeights ι (RelativeRealization.ι F W n a z) = z.2.map (cellVertices ι a) := rfl

private theorem continuous_relWeight (v : V) :
    Continuous (fun z : RelativeRealization.Space F ↦ (relWeights ι z).weights v) := by
  apply isQuotientMap_quot_mk.continuous_iff.2
  apply continuous_sigma
  rintro ⟨W, n, a⟩
  exact (StdSimplex.continuous_weights_apply ℝ v).comp
    ((StdSimplex.continuous_map ℝ (cellVertices ι a)).comp continuous_snd)

private theorem relWeights_support_subset_range {W : B} {n : SimplexCategory}
    (a : (F.obj (op W)).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) (v : V)
    (hv : (t.map (cellVertices ι a)).weights v ≠ 0) :
    v ∈ Set.range (cellVertices ι a) := by
  by_contra hnot
  exact hv (Finsupp.mapDomain_of_notMem_range _ _ hnot)

/-- For a monomorphism `ι : F ⟶ const (orderedSimplex V)` over a basis `B` closed under binary
intersections, every point of `RelativeRealization.Space F` is uniquely determined by its base point
in `X` and its barycentric weights in `StdSimplex ℝ V`. -/
private theorem relSpace_ext [Mono ι]
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    {y z : RelativeRealization.Space F}
    (hb : RelativeRealization.base F y = RelativeRealization.base F z)
    (hw : relWeights ι y = relWeights ι z) : y = z := by
  classical
  -- Reduce each point to its strictly-positive nondegenerate support simplex over its open.
  have reduce : ∀ (W : B) (n : SimplexCategory) (a : (F.obj (op W)).obj (op n))
      (x : W.1) (t : StdSimplex ℝ (Fin (n.len + 1))) (S : Finset V)
      (_ : (t.map (cellVertices ι a)).weights.support = S),
      ∃ (hS : S.Nonempty) (a' : (F.obj (op W)).obj (op ⦋S.card - 1⦌))
        (t' : StdSimplex ℝ (Fin ((S.card - 1) + 1))),
        cellVertices ι a' = ⟨fun i ↦ (S.orderIsoOfFin (show S.card = ⦋S.card - 1⦌.len + 1 from by
          change S.card = S.card - 1 + 1; have := Finset.card_pos.2 hS; omega) i).1,
          fun _ _ hij ↦ (S.orderIsoOfFin (show S.card = ⦋S.card - 1⦌.len + 1 from by
            change S.card = S.card - 1 + 1; have := Finset.card_pos.2 hS; omega)).monotone hij⟩ ∧
        t'.map (cellVertices ι a') = t.map (cellVertices ι a) ∧
        RelativeRealization.ι F W n a (x, t) = RelativeRealization.ι F W ⦋S.card - 1⦌ a' (x, t') := by
    intro W n a x t S hS_eq
    subst hS_eq
    let S : Finset V := (t.map (cellVertices ι a)).weights.support
    have hS : S.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have htot := (t.map (cellVertices ι a)).total
      rw [Finsupp.sum] at htot
      change ∑ a_1 ∈ S, (t.map (cellVertices ι a)).weights a_1 = 1 at htot
      rw [hE, Finset.sum_empty] at htot
      exact zero_ne_one htot
    have hcard : S.card = (S.card - 1) + 1 := by
      have := Finset.card_pos.2 hS; omega
    let eS := S.orderIsoOfFin hcard
    let I0 : Finset (Fin (n.len + 1)) := Finset.univ.filter (fun j ↦ cellVertices ι a j ∈ S)
    have hI0 : I0.Nonempty := by
      obtain ⟨v, hv⟩ := hS
      obtain ⟨j, hj⟩ := relWeights_support_subset_range ι a t v (Finsupp.mem_support_iff.1 hv)
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj ▸ hv⟩⟩
    have hcardI : I0.card = (I0.card - 1) + 1 := by
      have := Finset.card_pos.2 hI0; omega
    let eI := I0.orderIsoOfFin hcardI
    -- Face inclusion `α : ⦋I0.card - 1⦌ ⟶ n` keeping all indices mapping into `S`.
    let α : ⦋I0.card - 1⦌ ⟶ n :=
      SimplexCategory.Hom.mk ⟨fun j ↦ (eI j).1, fun _ _ h ↦ eI.monotone h⟩
    -- Surjective degeneracy `β : ⦋I0.card - 1⦌ ⟶ ⦋S.card - 1⦌` sending `j ↦ eS⁻¹(vertices(α j))`.
    let β : ⦋I0.card - 1⦌ ⟶ ⦋S.card - 1⦌ :=
      SimplexCategory.Hom.mk ⟨fun j ↦ eS.symm ⟨cellVertices ι a (eI j).1, (Finset.mem_filter.1 (eI j).2).2⟩,
        fun _ _ h ↦ eS.symm.monotone ((cellVertices ι a).monotone (eI.monotone h))⟩
    -- Monotone section `γ : ⦋S.card - 1⦌ ⟶ ⦋I0.card - 1⦌` choosing the least preimage of each `v ∈ S`.
    have hpre : ∀ k : Fin ((S.card - 1) + 1), ∃ j : Fin ((I0.card - 1) + 1),
        cellVertices ι a (eI j).1 = (eS k).1 := by
      intro k
      obtain ⟨i, hi⟩ := relWeights_support_subset_range ι a t (eS k).1
        (Finsupp.mem_support_iff.1 (eS k).2)
      have hiI : i ∈ I0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ (eS k).2⟩
      refine ⟨eI.symm ⟨i, hiI⟩, ?_⟩
      simpa using hi
    let γFun : Fin ((S.card - 1) + 1) → Fin ((I0.card - 1) + 1) := fun k ↦
      (Finset.univ.filter (fun j ↦ cellVertices ι a (eI j).1 = (eS k).1)).min' (by
        obtain ⟨j, hj⟩ := hpre k
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩)
    have hγSpec : ∀ k, cellVertices ι a (eI (γFun k)).1 = (eS k).1 := fun k ↦
      (Finset.mem_filter.1 (Finset.min'_mem
        (Finset.univ.filter fun j ↦ cellVertices ι a (eI j).1 = (eS k).1) _)).2
    have hγMono : Monotone γFun := by
      intro k₁ k₂ hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · by_contra hnot
        have hgt : γFun k₂ < γFun k₁ := lt_of_not_ge hnot
        have hle : cellVertices ι a (eI (γFun k₂)).1 ≤ cellVertices ι a (eI (γFun k₁)).1 :=
          (cellVertices ι a).monotone (eI.monotone hgt.le)
        rw [hγSpec k₂, hγSpec k₁] at hle
        exact absurd (eS.strictMono hlt) (not_lt_of_ge hle)
    let γ : ⦋S.card - 1⦌ ⟶ ⦋I0.card - 1⦌ := SimplexCategory.Hom.mk ⟨γFun, hγMono⟩
    let aI : (F.obj (op W)).obj (op ⦋I0.card - 1⦌) := (F.obj (op W)).map α.op a
    let a' : (F.obj (op W)).obj (op ⦋S.card - 1⦌) := (F.obj (op W)).map γ.op aI
    have ha'Vert : cellVertices ι a' = ⟨fun i ↦ (eS i).1, fun _ _ hij ↦ eS.monotone hij⟩ := by
      ext k
      change cellVertices ι ((F.obj (op W)).map γ.op ((F.obj (op W)).map α.op a)) k = (eS k).1
      rw [cellVertices_map, cellVertices_map]
      exact hγSpec k
    have haI_eq : aI = (F.obj (op W)).map β.op a' := by
      have hMonoW : Mono ((ι.app (op W)).app (op ⦋I0.card - 1⦌)) := inferInstance
      apply (mono_iff_injective _).1 hMonoW
      apply (orderedSimplexEquiv ⦋I0.card - 1⦌).injective
      change cellVertices ι aI = cellVertices ι ((F.obj (op W)).map β.op a')
      rw [cellVertices_map, cellVertices_map, ha'Vert]
      ext j
      change cellVertices ι a (eI j).1 =
        (eS (eS.symm ⟨cellVertices ι a (eI j).1, (Finset.mem_filter.1 (eI j).2).2⟩)).1
      rw [eS.apply_symm_apply]
    -- Lift `t` along `α` since `t` vanishes outside `I0`.
    obtain ⟨tI, htI⟩ := (StdSimplex.mem_range_map_iff α.toOrderHom t).2 (by
      intro j hj
      by_contra hne
      have hjS : cellVertices ι a j ∈ S := by
        have hpos : 0 < t.weights j := lt_of_le_of_ne (t.nonneg j) (Ne.symm hne)
        rw [Finsupp.mem_support_iff]
        apply ne_of_gt
        rw [StdSimplex.weights_map, mapDomain_apply_eq_sum]
        have hmem : j ∈ Finset.univ.filter (fun i ↦ cellVertices ι a i = cellVertices ι a j) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
        calc (0 : ℝ) < t.weights j := hpos
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ cellVertices ι a i = cellVertices ι a j),
              t.weights i :=
            Finset.single_le_sum (fun i _ ↦ t.nonneg i) hmem
          _ ≤ Finsupp.sum t.weights (fun i b ↦ if cellVertices ι a i = cellVertices ι a j then b else 0) := by
            rw [Finsupp.sum]
            apply le_of_eq
            rw [Finset.sum_filter]
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro i _ hi
            rw [Finsupp.notMem_support_iff.1 hi]
            simp
      have hjI : j ∈ I0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hjS⟩
      exact hj ⟨eI.symm ⟨j, hjI⟩, congrArg Subtype.val (eI.apply_symm_apply ⟨j, hjI⟩)⟩)
    let t' : StdSimplex ℝ (Fin ((S.card - 1) + 1)) := tI.map β.toOrderHom
    refine ⟨hS, a', t', ha'Vert, ?_, ?_⟩
    · calc t'.map (cellVertices ι a')
          = tI.map (fun j ↦ (cellVertices ι a') (β.toOrderHom j)) := by
              dsimp [t']; rw [StdSimplex.map_map]
        _ = tI.map (fun j ↦ (cellVertices ι a) (α.toOrderHom j)) := by
              congr 1; funext j
              rw [ha'Vert]
              change (eS (eS.symm ⟨cellVertices ι a (eI j).1, _⟩)).1 = cellVertices ι a (eI j).1
              rw [eS.apply_symm_apply]
        _ = (tI.map α.toOrderHom).map (cellVertices ι a) := (StdSimplex.map_map _ _ _).symm
        _ = t.map (cellVertices ι a) := by rw [htI]
    · calc RelativeRealization.ι F W n a (x, t)
          = RelativeRealization.ι F W n a (x, tI.map α.toOrderHom) := by rw [htI]
        _ = RelativeRealization.ι F W ⦋I0.card - 1⦌ aI (x, tI) :=
              (RelativeRealization.ι_simplex F W α a x tI).symm
        _ = RelativeRealization.ι F W ⦋I0.card - 1⦌ ((F.obj (op W)).map β.op a') (x, tI) := by
              rw [haI_eq]
        _ = RelativeRealization.ι F W ⦋S.card - 1⦌ a' (x, t') :=
              RelativeRealization.ι_simplex F W β a' x tI
  induction y using Quot.ind with
  | _ y =>
    induction z using Quot.ind with
    | _ z =>
      obtain ⟨⟨W₁, n₁, a₁⟩, x₁, t₁⟩ := y
      obtain ⟨⟨W₂, n₂, a₂⟩, x₂, t₂⟩ := z
      change (x₁ : X) = (x₂ : X) at hb
      change t₁.map (cellVertices ι a₁) = t₂.map (cellVertices ι a₂) at hw
      let S₁ := (t₁.map (cellVertices ι a₁)).weights.support
      have hSeq : (t₂.map (cellVertices ι a₂)).weights.support = S₁ :=
        congrArg (fun w : StdSimplex ℝ V ↦ w.weights.support) hw.symm
      obtain ⟨hS₁, a₁', t₁', hV₁, hW₁, hEq₁⟩ := reduce W₁ n₁ a₁ x₁ t₁ S₁ rfl
      obtain ⟨hS₂, a₂', t₂', hV₂, hW₂, hEq₂⟩ := reduce W₂ n₂ a₂ x₂ t₂ S₁ hSeq
      change RelativeRealization.ι F W₁ n₁ a₁ (x₁, t₁) = RelativeRealization.ι F W₂ n₂ a₂ (x₂, t₂)
      rw [hEq₁, hEq₂]
      let W₁₂ : B := ⟨W₁.1 ⊓ W₂.1, hInter2 W₁ W₂⟩
      let f₁ : W₁₂ ⟶ W₁ := homOfLE (show W₁₂.1 ≤ W₁.1 from inf_le_left)
      let f₂ : W₁₂ ⟶ W₂ := homOfLE (show W₁₂.1 ≤ W₂.1 from inf_le_right)
      let x₁₂ : W₁₂.1 := ⟨x₁.1, ⟨x₁.2, hb ▸ x₂.2⟩⟩
      have hx₁ : (⟨x₁₂.1, leOfHom f₁ x₁₂.2⟩ : W₁.1) = x₁ := Subtype.ext rfl
      have hx₂ : (⟨x₁₂.1, leOfHom f₂ x₁₂.2⟩ : W₂.1) = x₂ := Subtype.ext hb
      rw [← hx₁, ← hx₂, ← RelativeRealization.ι_restrict F f₁, ← RelativeRealization.ι_restrict F f₂]
      have ha_eq : (F.map f₁.op).app (op ⦋S₁.card - 1⦌) a₁' =
          (F.map f₂.op).app (op ⦋S₁.card - 1⦌) a₂' := by
        have hMonoW : Mono ((ι.app (op W₁₂)).app (op ⦋S₁.card - 1⦌)) := inferInstance
        apply (mono_iff_injective _).1 hMonoW
        apply (orderedSimplexEquiv ⦋S₁.card - 1⦌).injective
        change cellVertices ι ((F.map f₁.op).app (op ⦋S₁.card - 1⦌) a₁') =
          cellVertices ι ((F.map f₂.op).app (op ⦋S₁.card - 1⦌) a₂')
        rw [cellVertices_restrict, cellVertices_restrict, hV₁, hV₂]
      have ht_eq : t₁' = t₂' := by
        apply StdSimplex.weights_inj.1
        have hmap : t₁'.map (cellVertices ι a₁') = t₂'.map (cellVertices ι a₁') := by
          rw [hW₁, hw, ← hW₂, hV₁, hV₂]
        have hinj : Function.Injective (cellVertices ι a₁') := by
          rw [hV₁]
          intro i j hij
          exact (S₁.orderIsoOfFin (show S₁.card = ⦋S₁.card - 1⦌.len + 1 from by
            change S₁.card = S₁.card - 1 + 1; have := Finset.card_pos.2 hS₁; omega)).injective
            (Subtype.ext hij)
        ext i
        have h1 := congrArg (fun w : StdSimplex ℝ V ↦ w.weights (cellVertices ι a₁' i)) hmap
        rw [StdSimplex.weights_map, StdSimplex.weights_map,
          mapDomain_apply_eq_sum, mapDomain_apply_eq_sum] at h1
        rw [Finsupp.sum_fintype _ _ (by intro _; simp),
          Finsupp.sum_fintype _ _ (by intro _; simp)] at h1
        simpa [hinj.eq_iff] using h1
      rw [ha_eq, ht_eq]

/-- If `F` has principal support (`hasSupport`), then any point `z : |F|_X` whose barycentric
weights are strictly positive on a nonempty finite set `V₀` lies over the maximal support open
`U(V₀)`. -/
private theorem base_mem_support_of_pos_weights
    {V₀ : Finset V} {U : B}
    (hU : ∀ U' : B, U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U')))
    (z : RelativeRealization.Space F)
    (hpos : ∀ v ∈ V₀, 0 < (relWeights ι z).weights v) :
    RelativeRealization.base F z ∈ U.1 := by
  classical
  induction z using Quot.ind with
  | _ z =>
    obtain ⟨⟨W, n, a⟩, x, t⟩ := z
    rw [RelativeRealization.base_mk]
    have hWU : W ≤ U := by
      rw [hU W]
      -- Show `orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op W))`.
      intro d s_ord hs_ord
      rcases d with ⟨⟨m⟩⟩
      -- Every vertex of `s_ord` lies in `V₀`, hence in `Set.range (cellVertices ι a)`.
      have hVert : ∀ k : Fin (m + 1), ∃ j : Fin (n.len + 1),
          cellVertices ι a j = orderedSimplexEquiv ⦋m⦌ s_ord k := by
        intro k
        have hmem : orderedSimplexEquiv ⦋m⦌ s_ord k ∈ V₀ :=
          (mem_orderedSubSimplex_iff V₀ s_ord).1 hs_ord k
        exact relWeights_support_subset_range ι a t _ (ne_of_gt (hpos _ hmem))
      let θFun : Fin (m + 1) → Fin (n.len + 1) := fun k ↦
        (Finset.univ.filter (fun j ↦ cellVertices ι a j = orderedSimplexEquiv ⦋m⦌ s_ord k)).min' (by
          obtain ⟨j, hj⟩ := hVert k
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩)
      have hθSpec : ∀ k, cellVertices ι a (θFun k) = orderedSimplexEquiv ⦋m⦌ s_ord k := fun k ↦
        (Finset.mem_filter.1 (Finset.min'_mem
          (Finset.univ.filter fun j ↦ cellVertices ι a j = orderedSimplexEquiv ⦋m⦌ s_ord k) _)).2
      have hθMono : Monotone θFun := by
        intro k₁ k₂ hk
        rcases eq_or_lt_of_le ((orderedSimplexEquiv ⦋m⦌ s_ord).monotone hk) with heq | hlt
        · have hset : Finset.univ.filter (fun j ↦ cellVertices ι a j = orderedSimplexEquiv ⦋m⦌ s_ord k₁) =
              Finset.univ.filter (fun j ↦ cellVertices ι a j = orderedSimplexEquiv ⦋m⦌ s_ord k₂) := by
            ext j; simp [heq]
          exact le_of_eq (by dsimp [θFun]; congr 1)
        · by_contra hnot
          have hgt : θFun k₂ < θFun k₁ := lt_of_not_ge hnot
          have hle := (cellVertices ι a).monotone hgt.le
          rw [hθSpec k₂, hθSpec k₁] at hle
          exact absurd hlt (not_lt_of_ge hle)
      let θ : ⦋m⦌ ⟶ n := SimplexCategory.Hom.mk ⟨θFun, hθMono⟩
      refine ⟨(F.obj (op W)).map θ.op a, ?_⟩
      apply (orderedSimplexEquiv ⦋m⦌).injective
      change cellVertices ι ((F.obj (op W)).map θ.op a) = orderedSimplexEquiv ⦋m⦌ s_ord
      rw [cellVertices_map]
      ext k
      exact hθSpec k
    exact hWU x.2

/-- Open domain for the universal straight-line homotopy in `RelativeRealization.Space F`
towards a finite-dimensional target `b : C(P, StdSimplex ℝ V₀)` supported in closed sets `C v`. -/
private def straightDomain {P : Type v} [TopologicalSpace P] {V₀ : Finset V}
    (C : V₀ → Set P) : Set (RelativeRealization.Space F × (P × I)) :=
  { q | ∀ v : V₀, q.2.1 ∈ C v → 0 < (relWeights ι q.1).weights v.1 }

private theorem isOpen_straightDomain {P : Type v} [TopologicalSpace P] {V₀ : Finset V}
    (C : V₀ → Set P) (hC : ∀ v : V₀, IsClosed (C v)) :
    IsOpen (straightDomain ι C) := by
  have hEq : straightDomain ι C =
      ⋂ v : V₀, ((fun q : RelativeRealization.Space F × (P × I) ↦
          (relWeights ι q.1).weights v.1) ⁻¹' Set.Ioi 0) ∪
        ((fun q : RelativeRealization.Space F × (P × I) ↦ q.2.1) ⁻¹' (C v)ᶜ) := by
    ext q
    simp only [straightDomain, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_preimage,
      Set.mem_Ioi, Set.mem_compl_iff]
    exact forall_congr' fun v ↦ by tauto
  rw [hEq]
  exact isOpen_iInter_of_finite fun v ↦
    (isOpen_Ioi.preimage ((continuous_relWeight ι v.1).comp continuous_fst)).union
      ((hC v).isOpen_compl.preimage (continuous_fst.comp continuous_snd))

/-- Universal continuous straight-line homotopy inside `RelativeRealization.Space F` from `z` at
`t = 0` to `b(p)` at `t = 1` over the open domain `straightDomain ι C`. -/
private theorem exists_straightHomotopy [Mono ι]
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    {P : Type v} [TopologicalSpace P] [LocallyCompactSpace P]
    {V₀ : Finset V} (b : C(P, StdSimplex ℝ V₀))
    (C : V₀ → Set P) (hC : ∀ v : V₀, IsClosed (C v))
    (hbC : ∀ (v : V₀) (p : P), 0 < (b p).weights v → p ∈ C v) :
    ∃ H : C(straightDomain ι C, RelativeRealization.Space F),
      (∀ q, RelativeRealization.base F (H q) = RelativeRealization.base F q.1.1) ∧
      (∀ q (v : V), (relWeights ι (H q)).weights v =
        (1 - (q.1.2.2 : ℝ)) * (relWeights ι q.1.1).weights v +
          (q.1.2.2 : ℝ) * ((b q.1.2.1).map Subtype.val).weights v) := by
  classical
  let π : RelativeRealization.Cells F × (P × I) → RelativeRealization.Space F × (P × I) :=
    fun q ↦ (Quot.mk _ q.1, q.2)
  have hπ : Topology.IsQuotientMap π :=
    isQuotientMap_prod_left isQuotientMap_quot_mk
  have hΩ : IsOpen (straightDomain ι C) := isOpen_straightDomain ι C hC
  have hπΩ : Topology.IsQuotientMap (fun q : π ⁻¹' (straightDomain ι C) ↦
      (⟨π q.1, q.2⟩ : straightDomain ι C)) :=
    isQuotientMap_restrictPreimage_of_isOpen hπ hΩ
  -- Cell-level lift on each summand `((W, n, a), (x, s))` paired with `(p, t)`.
  let cellTarget (i : RelativeRealization.Index F) (p : P)
      (h : ∀ v : V₀, 0 < (b p).weights v → v.1 ∈ Set.range (cellVertices ι i.2.2)) :
      StdSimplex ℝ (Fin (i.2.1.len + 1)) := by
    let idx (v : V₀) (hv : v.1 ∈ Set.range (cellVertices ι i.2.2)) : Fin (i.2.1.len + 1) :=
      Classical.choose hv
    refine ⟨Finsupp.equivFunOnFinite.symm (fun j ↦
      ∑ v : V₀, if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
        if idx v hv = j then (b p).weights v else 0 else 0), ?_, ?_⟩
    · intro j
      exact Finset.sum_nonneg fun v _ ↦ by
        split_ifs <;> [exact (b p).nonneg v; exact le_rfl; exact le_rfl]
    · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      change ∑ j : Fin (i.2.1.len + 1),
          (∑ v : V₀, if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
            if idx v hv = j then (b p).weights v else 0 else 0) = 1
      rw [Finset.sum_comm]
      calc ∑ v : V₀, ∑ j : Fin (i.2.1.len + 1),
            (if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
              if idx v hv = j then (b p).weights v else 0 else 0)
          = ∑ v : V₀, (b p).weights v := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hv : v.1 ∈ Set.range (cellVertices ι i.2.2)
            · simp [hv]
            · have hzero : (b p).weights v = 0 := by
                by_contra hne
                exact hv (h v (lt_of_le_of_ne ((b p).nonneg v) (Ne.symm hne)))
              simp [hv, hzero]
        _ = 1 := by
            have htot := (b p).total
            rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
  have cellTarget_map (i : RelativeRealization.Index F) (p : P)
      (h : ∀ v : V₀, 0 < (b p).weights v → v.1 ∈ Set.range (cellVertices ι i.2.2)) :
      (cellTarget i p h).map (cellVertices ι i.2.2) = (b p).map Subtype.val := by
    apply StdSimplex.weights_inj.1
    ext w
    rw [StdSimplex.weights_map, StdSimplex.weights_map,
      mapDomain_apply_eq_sum, mapDomain_apply_eq_sum]
    rw [Finsupp.sum_fintype _ _ (by intro _; simp), Finsupp.sum_fintype _ _ (by intro _; simp)]
    change ∑ j : Fin (i.2.1.len + 1),
        (if cellVertices ι i.2.2 j = w then
          ∑ v : V₀, if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
            if Classical.choose hv = j then (b p).weights v else 0 else 0
        else 0) =
        ∑ v : V₀, if v.1 = w then (b p).weights v else 0
    have h1 : ∀ j : Fin (i.2.1.len + 1),
        (if cellVertices ι i.2.2 j = w then
          ∑ v : V₀, if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
            if Classical.choose hv = j then (b p).weights v else 0 else 0
        else 0) =
        ∑ v : V₀, if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
          if Classical.choose hv = j then
            if cellVertices ι i.2.2 j = w then (b p).weights v else 0
          else 0 else 0 := by
      intro j; split_ifs with hjw
      · refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl
      · simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v.1 ∈ Set.range (cellVertices ι i.2.2)
    · simp only [hv, ↓reduceDIte]
      rw [Finset.sum_ite_eq Finset.univ (Classical.choose hv)]
      simp [Classical.choose_spec hv]
    · simp only [hv, ↓reduceDIte, Finset.sum_const_zero]
      have hzero : (b p).weights v = 0 := by
        by_contra hne
        exact hv (h v (lt_of_le_of_ne ((b p).nonneg v) (Ne.symm hne)))
      simp [hzero]
  -- Cell-level convex combination on `π ⁻¹' (straightDomain ι C)`.
  let cellMap (q : π ⁻¹' (straightDomain ι C)) : RelativeRealization.Space F :=
    let i := q.1.1.1
    let x := q.1.1.2.1
    let s := q.1.1.2.2
    let p := q.1.2.1
    let t := q.1.2.2
    have hsupp : ∀ v : V₀, 0 < (b p).weights v → v.1 ∈ Set.range (cellVertices ι i.2.2) :=
      fun v hv ↦ relWeights_support_subset_range ι i.2.2 s v.1
        (ne_of_gt (q.2 v (hbC v p hv)))
    let w : StdSimplex ℝ (Fin (i.2.1.len + 1)) :=
      ⟨(1 - (t : ℝ)) • s.weights + (t : ℝ) • (cellTarget i p hsupp).weights,
        fun j ↦ add_nonneg
          (mul_nonneg (sub_nonneg.2 t.2.2) (s.nonneg j))
          (mul_nonneg t.2.1 ((cellTarget i p hsupp).nonneg j)),
        by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          have hs : ∑ j, s.weights j = 1 := by
            have := s.total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
          have ht' : ∑ j, (cellTarget i p hsupp).weights j = 1 := by
            have := (cellTarget i p hsupp).total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
          rw [hs, ht']; ring⟩
    RelativeRealization.ι F i.1 i.2.1 i.2.2 (x, w)
  have hCellBase : ∀ q : π ⁻¹' (straightDomain ι C),
      RelativeRealization.base F (cellMap q) = RelativeRealization.base F (π q.1).1 :=
    fun _ ↦ rfl
  have hCellWeights : ∀ (q : π ⁻¹' (straightDomain ι C)) (v : V),
      (relWeights ι (cellMap q)).weights v =
        (1 - (q.1.2.2 : ℝ)) * (relWeights ι (π q.1).1).weights v +
          (q.1.2.2 : ℝ) * ((b q.1.2.1).map Subtype.val).weights v := by
    intro q v
    let i := q.1.1.1
    let s := q.1.1.2.2
    let p := q.1.2.1
    let t := q.1.2.2
    have hsupp : ∀ v : V₀, 0 < (b p).weights v → v.1 ∈ Set.range (cellVertices ι i.2.2) :=
      fun v hv ↦ relWeights_support_subset_range ι i.2.2 s v.1
        (ne_of_gt (q.2 v (hbC v p hv)))
    have hcm : (cellTarget i p hsupp).map (cellVertices ι i.2.2) = (b p).map Subtype.val :=
      cellTarget_map i p hsupp
    change (Finsupp.mapDomain (cellVertices ι i.2.2)
        ((1 - (t : ℝ)) • s.weights + (t : ℝ) • (cellTarget i p hsupp).weights)) v =
      (1 - (t : ℝ)) * (Finsupp.mapDomain (cellVertices ι i.2.2) s.weights) v +
        (t : ℝ) * ((b p).map Subtype.val).weights v
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← StdSimplex.weights_map, ← StdSimplex.weights_map, hcm]
  -- `cellMap` factors through the quotient map `πΩ` by `relSpace_ext`.
  have hCellRespect : ∀ q₁ q₂ : π ⁻¹' (straightDomain ι C),
      (⟨π q₁.1, q₁.2⟩ : straightDomain ι C) = ⟨π q₂.1, q₂.2⟩ → cellMap q₁ = cellMap q₂ := by
    intro q₁ q₂ hq
    have hπeq : π q₁.1 = π q₂.1 := congrArg Subtype.val hq
    have h1 : (π q₁.1).1 = (π q₂.1).1 := congrArg Prod.fst hπeq
    have h2 : q₁.1.2 = q₂.1.2 := congrArg (fun z : RelativeRealization.Space F × (P × I) ↦ z.2) hπeq
    apply relSpace_ext ι hInter2
    · rw [hCellBase, hCellBase, h1]
    · apply StdSimplex.weights_inj.1; ext v
      rw [hCellWeights, hCellWeights, h1, h2]
  -- Continuity of `cellMap` on `π ⁻¹' (straightDomain ι C)` via `Homeomorph.sigmaProdDistrib`.
  have hCellCont : Continuous cellMap := by
    let SType := Σ i : RelativeRealization.Index F,
      { z : (i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × (P × I) //
        (⟨i, z.1⟩, z.2) ∈ π ⁻¹' (straightDomain ι C) }
    let toPre : SType → π ⁻¹' (straightDomain ι C) := fun ⟨i, z, hz⟩ ↦ ⟨(⟨i, z.1⟩, z.2), hz⟩
    let fromPre : π ⁻¹' (straightDomain ι C) → SType := fun ⟨(⟨i, z⟩, pt), h⟩ ↦ ⟨i, (z, pt), h⟩
    have hFromCont : Continuous fromPre := by
      let eSig : RelativeRealization.Cells F × (P × I) ≃ₜ
          Σ i : RelativeRealization.Index F,
            (i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × (P × I) := Homeomorph.sigmaProdDistrib
      have hEmb : Topology.IsInducing (fun s : SType ↦ (⟨s.1, s.2.1⟩ :
          Σ i : RelativeRealization.Index F,
            (i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × (P × I))) := by
        rw [Topology.isInducing_iff]
        ext U
        simp only [isOpen_sigma_iff, isOpen_induced_iff]
        constructor
        · intro hU
          let V : ∀ i : RelativeRealization.Index F,
              Set ((i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × (P × I)) :=
            fun i ↦ Classical.choose (hU i)
          have hVopen : ∀ i, IsOpen (V i) := fun i ↦ (Classical.choose_spec (hU i)).1
          have hVeq : ∀ i, Subtype.val ⁻¹' (V i) = Sigma.mk i ⁻¹' U :=
            fun i ↦ (Classical.choose_spec (hU i)).2
          refine ⟨{ p | p.2 ∈ V p.1 }, fun i ↦ hVopen i, ?_⟩
          ext ⟨i, z, hz⟩
          change z ∈ V i ↔ (⟨i, z, hz⟩ : SType) ∈ U
          exact Set.ext_iff.1 (hVeq i) ⟨z, hz⟩
        · rintro ⟨W, hW, rfl⟩ i
          exact ⟨_, hW i, by ext ⟨z, hz⟩; rfl⟩
      rw [hEmb.continuous_iff]
      exact eSig.continuous.comp continuous_subtype_val
    have hToCont : Continuous (cellMap ∘ toPre) := by
      apply continuous_sigma
      intro i
      let Dom := { z : (i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × (P × I) //
        (⟨i, z.1⟩, z.2) ∈ π ⁻¹' (straightDomain ι C) }
      let wFun (q : Dom) : StdSimplex ℝ (Fin (i.2.1.len + 1)) :=
        let s := q.1.1.2
        let p := q.1.2.1
        let t := q.1.2.2
        have hsupp : ∀ v : V₀, 0 < (b p).weights v → v.1 ∈ Set.range (cellVertices ι i.2.2) :=
          fun v hv ↦ relWeights_support_subset_range ι i.2.2 s v.1
            (ne_of_gt (q.2 v (hbC v p hv)))
        ⟨(1 - (t : ℝ)) • s.weights + (t : ℝ) • (cellTarget i p hsupp).weights,
          fun j ↦ add_nonneg
            (mul_nonneg (sub_nonneg.2 t.2.2) (s.nonneg j))
            (mul_nonneg t.2.1 ((cellTarget i p hsupp).nonneg j)),
          by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum]
            have hs : ∑ j, s.weights j = 1 := by
              have := s.total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
            have ht' : ∑ j, (cellTarget i p hsupp).weights j = 1 := by
              have := (cellTarget i p hsupp).total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
            rw [hs, ht']; ring⟩
      have hwCont : Continuous wFun := by
        rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (i.2.1.len + 1))).continuous_iff]
        apply continuous_pi
        intro j
        have htCont : Continuous (fun q : Dom ↦ (q.1.2.2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
        have hpCont : Continuous (fun q : Dom ↦ q.1.2.1) :=
          continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
        have hsCont : Continuous (fun q : Dom ↦ q.1.1.2.weights j) :=
          (StdSimplex.continuous_weights_apply ℝ j).comp
            (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
        let term (v : V₀) (q : Dom) : ℝ :=
          if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
            if Classical.choose hv = j then (b q.1.2.1).weights v else 0 else 0
        have hterm : ∀ v : V₀, Continuous (term v) := by
          intro v
          dsimp only [term]
          by_cases hv : v.1 ∈ Set.range (cellVertices ι i.2.2)
          · simp only [hv, ↓reduceDIte]
            by_cases hj : Classical.choose hv = j
            · simp only [hj, ↓reduceIte]
              exact (StdSimplex.continuous_weights_apply ℝ v).comp (b.continuous.comp hpCont)
            · simp only [hj, ↓reduceIte]; exact continuous_const
          · simp only [hv, ↓reduceDIte]; exact continuous_const
        have hbCont : Continuous (fun q : Dom ↦ ∑ v : V₀, term v q) := by
          refine Finset.induction_on (Finset.univ : Finset V₀)
            (by simpa using (continuous_const : Continuous (fun _ : Dom ↦ (0 : ℝ))))
            (fun a s ha hs ↦ ?_)
          exact ((hterm a).add hs).congr fun q ↦ (Finset.sum_insert (f := fun v ↦ term v q) ha).symm
        exact ((continuous_const.sub htCont).mul hsCont).add (htCont.mul hbCont)
      exact (RelativeRealization.ι F i.1 i.2.1 i.2.2).continuous.comp
        ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk hwCont)
    exact hToCont.comp hFromCont
  -- Descend `cellMap` along the quotient map `πΩ`.
  let HFun : straightDomain ι C → RelativeRealization.Space F := fun q ↦
    cellMap (Classical.choose (hπΩ.surjective q))
  have hHComp : ∀ q : π ⁻¹' (straightDomain ι C), HFun ⟨π q.1, q.2⟩ = cellMap q := fun q ↦
    hCellRespect _ q (Classical.choose_spec (hπΩ.surjective ⟨π q.1, q.2⟩))
  have hHCont : Continuous HFun := by
    rw [hπΩ.continuous_iff]
    exact hCellCont.congr (fun q ↦ (hHComp q).symm)
  refine ⟨⟨HFun, hHCont⟩, fun q ↦ ?_, fun q v ↦ ?_⟩
  · obtain ⟨q', hq'⟩ := hπΩ.surjective q
    rw [← hq']
    exact (congrArg (RelativeRealization.base F) (hHComp q')).trans (hCellBase q')
  · obtain ⟨q', hq'⟩ := hπΩ.surjective q
    rw [← hq']
    exact (congrArg (fun z ↦ (relWeights ι z).weights v) (hHComp q')).trans (hCellWeights q' v)

end SubOrderedSimplexSpace

section RealizationBridge

/-- Pasting lemma for a finite cover of a topological space by closed sets. -/
private theorem continuous_of_finite_closed_cover {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {ι : Type*} [Finite ι] (K : ι → Set α)
    (hClosed : ∀ i, IsClosed (K i)) (hCover : ∀ x, ∃ i, x ∈ K i)
    (f : α → β) (hf : ∀ i, ContinuousOn f (K i)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hEq : f ⁻¹' s = ⋃ i, (K i ∩ f ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨i, hi⟩ := hCover x; ⟨i, hi, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  rw [hEq]
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  obtain ⟨t, ht, hteq⟩ := (continuousOn_iff_isClosed.1 (hf i)) s hs
  rw [Set.inter_comm, hteq]
  exact ht.inter (hClosed i)

/-- Every continuous barycentric-weight map on `|orderedSimplex V|`. -/
private def orderedRealWeights (V : Type u) [LinearOrder V] :
    C(|orderedSimplex V|, StdSimplex ℝ V) :=
  let toW {m : SimplexCategoryᵒᵖ} (a : (orderedSimplex V).obj m) :
      C(StdSimplex ℝ (Fin (m.unop.len + 1)), StdSimplex ℝ V) :=
    ⟨fun w ↦ w.map (orderedSimplexEquiv m.unop a),
      StdSimplex.continuous_map ℝ (orderedSimplexEquiv m.unop a)⟩
  let singularW : orderedSimplex V ⟶ TopCat.toSSet.obj (TopCat.of (StdSimplex ℝ V)) :=
    { app m := ↾fun a ↦ (TopCat.toSSetObjEquiv (TopCat.of (StdSimplex ℝ V)) m).symm (toW a)
      naturality m n f := by
        apply ConcreteCategory.hom_ext; intro a
        apply (TopCat.toSSetObjEquiv _ n).injective
        apply ContinuousMap.ext; intro w
        have h := TopCat.toSSetObjEquiv_naturality_apply
          (X := TopCat.of (StdSimplex ℝ V)) f.unop
          ((TopCat.toSSetObjEquiv _ m).symm (toW a)) w
        change TopCat.toSSetObjEquiv _ n
          ((TopCat.toSSet.obj (TopCat.of (StdSimplex ℝ V))).map f
            ((TopCat.toSSetObjEquiv _ m).symm (toW a))) w = _ at h
        rw [Equiv.apply_symm_apply] at h
        change TopCat.toSSetObjEquiv _ n ((TopCat.toSSetObjEquiv _ n).symm (toW ((orderedSimplex V).map f a))) w =
          TopCat.toSSetObjEquiv _ n
            ((TopCat.toSSet.obj (TopCat.of (StdSimplex ℝ V))).map f
              ((TopCat.toSSetObjEquiv _ m).symm (toW a))) w
        rw [Equiv.apply_symm_apply, h]
        exact (StdSimplex.map_map w f.unop.toOrderHom (orderedSimplexEquiv m.unop a)).symm }
  ((sSetTopAdj.homEquiv _ _).symm singularW).hom

private theorem orderedRealWeights_realizationPoint {V : Type u} [LinearOrder V]
    {n : ℕ} (a : (orderedSimplex V) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    orderedRealWeights V (realizationPoint a w) = w.map (orderedSimplexEquiv ⦋n⦌ a) := by
  dsimp only [orderedRealWeights]
  change ((sSetTopAdj.homEquiv _ _).symm _) (realizationPoint a w) = _
  rw [realizationPoint_homEquiv_apply, Equiv.apply_symm_apply]
  change (TopCat.toSSetObjEquiv (TopCat.of (StdSimplex ℝ V)) (op ⦋n⦌)
    ((TopCat.toSSetObjEquiv (TopCat.of (StdSimplex ℝ V)) (op ⦋n⦌)).symm _)) w = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- A nondegenerate simplex in a subcomplex `j : K ⟶ orderedSimplex V` has strictly increasing
(hence injective) vertex map into `V`. -/
private theorem strictMono_of_nonDegenerate_mono {K : SSet.{u}} {V : Type u} [LinearOrder V]
    (j : K ⟶ orderedSimplex V) [Mono j] {d : ℕ} (s : K.nonDegenerate d) :
    StrictMono (orderedSimplexEquiv ⦋d⦌ (j.app (op ⦋d⦌) s.1)) := by
  have hmono := (orderedSimplexEquiv ⦋d⦌ (j.app (op ⦋d⦌) s.1)).monotone
  intro a b hab
  apply lt_of_le_of_ne (hmono hab.le)
  intro heq
  have ha_lt_b : a.1 < b.1 := hab
  have hb_lt : b.1 < d + 1 := b.2
  have ha1_lt : a.1 + 1 < d + 1 := by omega
  let a1 : Fin (d + 1) := ⟨a.1 + 1, ha1_lt⟩
  have ha_le_a1 : a ≤ a1 := Nat.le_succ a.1
  have ha1_le_b : a1 ≤ b := hab
  have heq_adj : orderedSimplexEquiv ⦋d⦌ (j.app (op ⦋d⦌) s.1) a =
      orderedSimplexEquiv ⦋d⦌ (j.app (op ⦋d⦌) s.1) a1 :=
    le_antisymm (hmono ha_le_a1) (heq ▸ hmono ha1_le_b)
  have hd : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨m, rfl⟩ := hd
  let i : Fin (m + 1) := ⟨a.1, by omega⟩
  have hface : (j.app (op ⦋m + 1⦌)) s.1 =
      (j.app (op ⦋m + 1⦌)) (K.map (SimplexCategory.σ i).op (K.map (SimplexCategory.δ i.succ).op s.1)) := by
    apply (orderedSimplexEquiv ⦋m + 1⦌).injective
    have hnat1 : j.app (op ⦋m + 1⦌) (K.map (SimplexCategory.σ i).op (K.map (SimplexCategory.δ i.succ).op s.1)) =
        (orderedSimplex V).map (SimplexCategory.σ i).op
          (j.app (op ⦋m⦌) (K.map (SimplexCategory.δ i.succ).op s.1)) :=
      ConcreteCategory.congr_hom (j.naturality (SimplexCategory.σ i).op)
        (K.map (SimplexCategory.δ i.succ).op s.1)
    have hnat2 : j.app (op ⦋m⦌) (K.map (SimplexCategory.δ i.succ).op s.1) =
        (orderedSimplex V).map (SimplexCategory.δ i.succ).op (j.app (op ⦋m + 1⦌) s.1) :=
      ConcreteCategory.congr_hom (j.naturality (SimplexCategory.δ i.succ).op) s.1
    rw [hnat1, hnat2]
    ext k
    change orderedSimplexEquiv ⦋m + 1⦌ (j.app (op ⦋m + 1⦌) s.1) k =
      orderedSimplexEquiv ⦋m + 1⦌ (j.app (op ⦋m + 1⦌) s.1) (i.succ.succAbove (i.predAbove k))
    by_cases hk : k.1 = a.1 + 1
    · have hk_eq : k = a1 := Fin.ext hk
      rw [hk_eq]
      have hpred : i.predAbove a1 = i := by
        have hlt : i.castSucc < a1 := by
          change a.1 < a.1 + 1; omega
        rw [Fin.predAbove_of_castSucc_lt i a1 hlt]
        apply Fin.ext
        simp [i, a1]
      have hsucc : i.succ.succAbove i = a := by
        have hlt : i.castSucc < i.succ := by
          change a.1 < a.1 + 1; omega
        rw [Fin.succAbove_of_castSucc_lt i.succ i hlt]
        exact Fin.ext rfl
      rw [hpred, hsucc]
      exact heq_adj.symm
    · have hid : i.succ.succAbove (i.predAbove k) = k := by
        by_cases hlt : i.castSucc < k
        · rw [Fin.predAbove_of_castSucc_lt i k hlt]
          have hle : i.succ ≤ (k.pred (Fin.ne_zero_of_lt hlt)).castSucc := by
            change a.1 + 1 ≤ k.1 - 1
            change a.1 < k.1 at hlt
            omega
          rw [Fin.succAbove_of_le_castSucc i.succ _ hle]
          apply Fin.ext
          change k.1 - 1 + 1 = k.1
          change a.1 < k.1 at hlt
          omega
        · have hle : k ≤ i.castSucc := le_of_not_gt hlt
          rw [Fin.predAbove_of_le_castSucc i k hle]
          have hlt2 : (k.castPred (ne_of_lt (lt_of_le_of_lt hle (Fin.castSucc_lt_last i)))).castSucc <
              i.succ := by
            change k.1 < a.1 + 1
            change k.1 ≤ a.1 at hle
            omega
          rw [Fin.succAbove_of_castSucc_lt i.succ _ hlt2]
          exact Fin.ext rfl
      rw [hid]
  have hdeg : s.1 ∈ K.degenerate (m + 1) := by
    have hMono : Mono (j.app (op ⦋m + 1⦌)) := inferInstance
    have hs_eq : s.1 = K.map (SimplexCategory.σ i).op (K.map (SimplexCategory.δ i.succ).op s.1) :=
      (mono_iff_injective _).1 hMono hface
    exact ⟨m, Nat.lt_succ_self m, SimplexCategory.σ i, K.map (SimplexCategory.δ i.succ).op s.1, hs_eq.symm⟩
  exact s.2 hdeg

/-- Two strictly increasing functions `Fin n → V` with the same range are equal. -/
private theorem strictMono_eq_of_range_eq {V : Type u} [LinearOrder V] {n : ℕ}
    {f g : Fin n → V} (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) : f = g := by
  have hAux : ∀ m : ℕ, ∀ (hm : m < n), f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let k : Fin n := ⟨m, hm⟩
      rcases lt_trichotomy (f k) (g k) with hlt | heq | hgt
      · have hmem : f k ∈ Set.range g := hr ▸ Set.mem_range_self k
        obtain ⟨j, hj⟩ := hmem
        have hjlt : j < k := by
          by_contra hge
          exact absurd (hj ▸ hlt) (not_lt_of_ge (hg.monotone (le_of_not_gt hge)))
        have hj_eq : f j = g j := ih j.1 hjlt j.2
        have hfj : f j = f k := hj_eq.trans hj
        exact absurd (hf.injective hfj) (ne_of_lt hjlt)
      · exact heq
      · have hmem : g k ∈ Set.range f := hr.symm ▸ Set.mem_range_self k
        obtain ⟨j, hj⟩ := hmem
        have hjlt : j < k := by
          by_contra hge
          exact absurd (hj ▸ hgt) (not_lt_of_ge (hf.monotone (le_of_not_gt hge)))
        have hj_eq : f j = g j := ih j.1 hjlt j.2
        have hgj : g j = g k := hj_eq.symm.trans hj
        exact absurd (hg.injective hgj) (ne_of_lt hjlt)
  funext k
  exact hAux k.1 k.2

/-- For any monomorphism `j : K ⟶ orderedSimplex V`, the barycentric weight map
`|K| ⟶ |orderedSimplex V| ⟶ StdSimplex ℝ V` is injective. -/
private theorem injective_orderedRealWeights_comp {K : SSet.{u}} {V : Type u} [LinearOrder V]
    (j : K ⟶ orderedSimplex V) [Mono j] :
    Function.Injective (fun z : |K| ↦ orderedRealWeights V (toTop.map j z)) := by
  intro z₁ z₂ h
  obtain ⟨⟨s₁, w₁⟩, rfl⟩ := (bijective_positive_realizationPoint K).2 z₁
  obtain ⟨⟨s₂, w₂⟩, rfl⟩ := (bijective_positive_realizationPoint K).2 z₂
  dsimp only at h
  rw [realizationPoint_naturality, realizationPoint_naturality,
    orderedRealWeights_realizationPoint, orderedRealWeights_realizationPoint] at h
  have hS₁ : StrictMono (orderedSimplexEquiv ⦋s₁.dim⦌ (j.app (op ⦋s₁.dim⦌) s₁.simplex)) :=
    strictMono_of_nonDegenerate_mono j ⟨s₁.simplex, s₁.nonDegenerate⟩
  have hS₂ : StrictMono (orderedSimplexEquiv ⦋s₂.dim⦌ (j.app (op ⦋s₂.dim⦌) s₂.simplex)) :=
    strictMono_of_nonDegenerate_mono j ⟨s₂.simplex, s₂.nonDegenerate⟩
  have hsupp₁ : (w₁.1.map (orderedSimplexEquiv ⦋s₁.dim⦌ (j.app (op ⦋s₁.dim⦌) s₁.simplex))).weights.support =
      Finset.univ.image (orderedSimplexEquiv ⦋s₁.dim⦌ (j.app (op ⦋s₁.dim⦌) s₁.simplex)) := by
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i ↦ w₁.1.nonneg i)]
    congr 1; ext i; simp [Finsupp.mem_support_iff, ne_of_gt (w₁.2 i)]
  have hsupp₂ : (w₂.1.map (orderedSimplexEquiv ⦋s₂.dim⦌ (j.app (op ⦋s₂.dim⦌) s₂.simplex))).weights.support =
      Finset.univ.image (orderedSimplexEquiv ⦋s₂.dim⦌ (j.app (op ⦋s₂.dim⦌) s₂.simplex)) := by
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i ↦ w₂.1.nonneg i)]
    congr 1; ext i; simp [Finsupp.mem_support_iff, ne_of_gt (w₂.2 i)]
  have hImgEq : Finset.univ.image (orderedSimplexEquiv ⦋s₁.dim⦌ (j.app (op ⦋s₁.dim⦌) s₁.simplex)) =
      Finset.univ.image (orderedSimplexEquiv ⦋s₂.dim⦌ (j.app (op ⦋s₂.dim⦌) s₂.simplex)) := by
    rw [← hsupp₁, ← hsupp₂, h]
  have hDim : s₁.dim = s₂.dim := by
    have hc1 := Finset.card_image_of_injective Finset.univ hS₁.injective
    have hc2 := Finset.card_image_of_injective Finset.univ hS₂.injective
    rw [Finset.card_fin] at hc1 hc2
    have hc := congrArg Finset.card hImgEq
    rw [hc1, hc2] at hc
    change s₁.dim + 1 = s₂.dim + 1 at hc; omega
  obtain ⟨d₁, x₁, rfl⟩ := s₁.mk_surjective
  obtain ⟨d₂, x₂, rfl⟩ := s₂.mk_surjective
  change d₁ = d₂ at hDim
  subst hDim
  have hS₁' : StrictMono (orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₁.1)) := hS₁
  have hS₂' : StrictMono (orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₂.1)) := hS₂
  have hImgEq' : Finset.univ.image (orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₁.1)) =
      Finset.univ.image (orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₂.1)) := hImgEq
  have hVertEq : orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₁.1) =
      orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₂.1) := by
    apply OrderHom.ext
    apply strictMono_eq_of_range_eq hS₁' hS₂'
    ext v
    have hmem := Finset.ext_iff.1 hImgEq' v
    simpa [Set.mem_range] using hmem
  have hxEq : x₁ = x₂ := by
    have hMono : Mono (j.app (op ⦋d₁⦌)) := inferInstance
    exact Subtype.ext ((mono_iff_injective _).1 hMono ((orderedSimplexEquiv ⦋d₁⦌).injective hVertEq))
  subst hxEq
  have hwEq : w₁.1 = w₂.1 := by
    let u₁ : StdSimplex ℝ (Fin (d₁ + 1)) := w₁.1
    let u₂ : StdSimplex ℝ (Fin (d₁ + 1)) := w₂.1
    let f : Fin (d₁ + 1) → V := orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₁.1)
    have hfInj : Function.Injective f := hS₁'.injective
    have hu : u₁ = u₂ := by
      apply StdSimplex.weights_inj.1
      ext k
      have hmap : u₁.map f = u₂.map f := h
      have h1 := congrArg (fun u : StdSimplex ℝ V ↦ u.weights (f k)) hmap
      rw [StdSimplex.weights_map, StdSimplex.weights_map,
        mapDomain_apply_eq_sum, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp), Finsupp.sum_fintype _ _ (by intro _; simp)] at h1
      simpa [hfInj.eq_iff] using h1
    exact hu
  change realizationPoint x₁.1 w₁.1 = realizationPoint x₁.1 w₂.1
  rw [hwEq]

/-- Every compact subset of the geometric realization `|K|` of a subcomplex
`j : K ⟶ orderedSimplex V` meets only finitely many positive nondegenerate cells of `K`. -/
private theorem finite_cells_of_isCompact {K : SSet.{u}} {V : Type u} [LinearOrder V]
    (j : K ⟶ orderedSimplex V) [Mono j] {C : Set |K|} (hC : IsCompact C) :
    let cellOf : |K| → K.N := fun z ↦
      ((Equiv.ofBijective _ (bijective_positive_realizationPoint K)).symm z).1
    (cellOf '' C).Finite := by
  classical
  let ePos := Equiv.ofBijective _ (bijective_positive_realizationPoint K)
  let cellOf : |K| → K.N := fun z ↦ (ePos.symm z).1
  let cellVerts (s : K.N) : Finset V :=
    Finset.univ.image (orderedSimplexEquiv ⦋s.dim⦌ (j.app (op ⦋s.dim⦌) s.simplex))
  have hCellVerts_eq : ∀ z : |K|,
      (orderedRealWeights V (toTop.map j z)).weights.support = cellVerts (cellOf z) := by
    intro z
    obtain ⟨⟨s, w⟩, rfl⟩ := ePos.surjective z
    have hcell : cellOf (ePos ⟨s, w⟩) = s := congrArg Sigma.fst (ePos.symm_apply_apply ⟨s, w⟩)
    rw [hcell]
    change (orderedRealWeights V (toTop.map j (realizationPoint s.simplex w.1))).weights.support = _
    rw [realizationPoint_naturality, orderedRealWeights_realizationPoint, StdSimplex.weights_map,
      Finsupp.support_mapDomain_of_nonneg (fun i ↦ w.1.nonneg i)]
    congr 1; ext i; simp [Finsupp.mem_support_iff, ne_of_gt (w.2 i)]
  have hCellVerts_inj : Function.Injective cellVerts := by
    intro s₁ s₂ hImgEq
    have hS₁ := strictMono_of_nonDegenerate_mono j ⟨s₁.simplex, s₁.nonDegenerate⟩
    have hS₂ := strictMono_of_nonDegenerate_mono j ⟨s₂.simplex, s₂.nonDegenerate⟩
    have hDim : s₁.dim = s₂.dim := by
      have hc1 := Finset.card_image_of_injective Finset.univ hS₁.injective
      have hc2 := Finset.card_image_of_injective Finset.univ hS₂.injective
      rw [Finset.card_fin] at hc1 hc2
      have hc := congrArg Finset.card hImgEq
      rw [hc1, hc2] at hc
      change s₁.dim + 1 = s₂.dim + 1 at hc; omega
    obtain ⟨d₁, x₁, rfl⟩ := s₁.mk_surjective
    obtain ⟨d₂, x₂, rfl⟩ := s₂.mk_surjective
    change d₁ = d₂ at hDim
    subst hDim
    have hS₁' : StrictMono (orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₁.1)) := hS₁
    have hS₂' : StrictMono (orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₂.1)) := hS₂
    have hImgEq' : Finset.univ.image (orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₁.1)) =
        Finset.univ.image (orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₂.1)) := hImgEq
    have hVertEq : orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₁.1) =
        orderedSimplexEquiv ⦋d₁⦌ (j.app (op ⦋d₁⦌) x₂.1) := by
      apply OrderHom.ext
      apply strictMono_eq_of_range_eq hS₁' hS₂'
      ext v; have hmem := Finset.ext_iff.1 hImgEq' v; simpa [Set.mem_range] using hmem
    have hMono : Mono (j.app (op ⦋d₁⦌)) := inferInstance
    have hxEq : x₁.1 = x₂.1 :=
      (mono_iff_injective _).1 hMono ((orderedSimplexEquiv ⦋d₁⦌).injective hVertEq)
    exact congrArg (fun x : K.nonDegenerate d₁ ↦ SSet.N.mk x.1 x.2) (Subtype.ext hxEq)
  by_contra hInf
  have : Infinite ↑(cellOf '' C) := Set.infinite_coe_iff.2 hInf
  let f := Infinite.natEmbedding ↑(cellOf '' C)
  have hf : Function.Injective f := f.injective
  let z : ℕ → |K| := fun k ↦ Classical.choose (f k).2
  have hzC : ∀ k, z k ∈ C := fun k ↦ (Classical.choose_spec (f k).2).1
  have hzCell : ∀ k, cellOf (z k) = (f k).1 := fun k ↦ (Classical.choose_spec (f k).2).2
  have hzInj : Function.Injective z := fun k₁ k₂ h ↦
    hf (Subtype.ext (by rw [← hzCell k₁, ← hzCell k₂, h]))
  -- Every subset `T ⊆ Set.range z` is closed in `|K|`.
  have hClosedSub : ∀ T : Set |K|, T ⊆ Set.range z → IsClosed T := by
    intro T hT
    apply (TopCat.isClosed_iff_of_isColimit _ (isColimitOfPreserves toTop (denseAtUliftYoneda K)) T).2
    intro g
    let gh : stdSimplex.{u}.obj g.left ⟶ K := g.hom
    let x : K _⦋g.left.len⦌ := SSet.yonedaEquiv gh
    have hEqPre : (toTop.map gh) ⁻¹' T =
        g.left.toTopHomeo ⁻¹' (realizationPoint x ⁻¹' T) := by
      ext y
      have hy : realizationPoint x (g.left.toTopHomeo y) = toTop.map gh y := by
        change toTop.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv gh))
            (g.left.toTopHomeo.symm (g.left.toTopHomeo y)) = toTop.map gh y
        rw [SSet.yonedaEquiv.symm_apply_apply, Homeomorph.symm_apply_apply]
      change (toTop.map gh) y ∈ T ↔ realizationPoint x (g.left.toTopHomeo y) ∈ T
      rw [hy]
    change IsClosed ((toTop.map gh) ⁻¹' T)
    rw [hEqPre]
    apply IsClosed.preimage g.left.toTopHomeo.continuous
    let A_x : Finset V := Finset.univ.image (orderedSimplexEquiv ⦋g.left.len⦌ (j.app (op ⦋g.left.len⦌) x))
    let Idx : Set ℕ := Set.ofPred (fun k : ℕ ↦ z k ∈ Set.range (realizationPoint x))
    have hFinIdx : Idx.Finite := by
      have hInjMap : Function.Injective (fun k : Idx ↦
          (⟨cellVerts (cellOf (z k.1)), by
            obtain ⟨w, hw⟩ := k.2
            rw [Finset.mem_powerset, ← hCellVerts_eq, ← hw, realizationPoint_naturality,
              orderedRealWeights_realizationPoint, StdSimplex.weights_map,
              Finsupp.support_mapDomain_of_nonneg (fun i ↦ w.nonneg i)]
            exact Finset.image_subset_image (Finset.subset_univ _)⟩ : A_x.powerset)) := by
        rintro ⟨k₁, _⟩ ⟨k₂, _⟩ h
        have h1 : cellVerts (cellOf (z k₁)) = cellVerts (cellOf (z k₂)) := congrArg Subtype.val h
        have h2 : cellOf (z k₁) = cellOf (z k₂) := hCellVerts_inj h1
        exact Subtype.ext (hf (Subtype.ext (by rw [← hzCell k₁, ← hzCell k₂, h2])))
      have : Finite Idx := Finite.of_injective _ hInjMap
      exact Set.toFinite Idx
    let IdxT : Set ℕ := Set.ofPred (fun k : ℕ ↦ z k ∈ T ∧ z k ∈ Set.range (realizationPoint x))
    have hFinT : IdxT.Finite :=
      hFinIdx.subset fun _ hk ↦ hk.2
    have hPreEq : realizationPoint x ⁻¹' T =
        ⋃ k ∈ IdxT, realizationPoint x ⁻¹' {z k} := by
      ext w
      simp only [IdxT, Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro hw
        obtain ⟨k, hk⟩ := hT hw
        exact ⟨k, ⟨hk ▸ hw, ⟨w, hk.symm⟩⟩, hk.symm⟩
      · rintro ⟨k, ⟨hkT, _⟩, hwk⟩
        rwa [hwk]
    rw [hPreEq]
    have : T2Space |K| := t2Space_realization K
    exact hFinT.isClosed_biUnion fun k _ ↦
      isClosed_singleton.preimage (continuous_realizationPoint x)
  have hD_closed : IsClosed (Set.range z) := hClosedSub (Set.range z) le_rfl
  have hD_compact : IsCompact (Set.range z) :=
    hC.of_isClosed_subset hD_closed (by rintro _ ⟨k, rfl⟩; exact hzC k)
  let Ucov (k : ℕ) : Set |K| := (Set.range z \ {z k})ᶜ
  have hUopen : ∀ k, IsOpen (Ucov k) := fun k ↦ (hClosedSub _ Set.sdiff_subset).isOpen_compl
  have hUsub : Set.range z ⊆ ⋃ k : ℕ, Ucov k := by
    rintro _ ⟨k, rfl⟩
    exact Set.mem_iUnion.2 ⟨k, fun h ↦ h.2 rfl⟩
  obtain ⟨sFin, hsFin⟩ := hD_compact.elim_finite_subcover Ucov hUopen hUsub
  have hRangeSub : Set.range z ⊆ z '' (sFin : Set ℕ) := by
    rintro _ ⟨k, rfl⟩
    have hk := hsFin (Set.mem_range_self k)
    simp only [Set.mem_iUnion, exists_prop] at hk
    obtain ⟨m, hm, hkm⟩ := hk
    have hkeq : k = m := by
      by_contra hne
      exact hkm ⟨Set.mem_range_self k, fun heq ↦ hne (hzInj heq)⟩
    exact ⟨m, hm, congrArg z hkeq.symm⟩
  exact (Set.infinite_range_of_injective hzInj) ((sFin.finite_toSet.image z).subset hRangeSub)

/-- Given a cellular subpresheaf `ι : F ⟶ const (orderedSimplex V)` over a basis closed under
binary intersections, any continuous map `s : C(P, |F(U)|)` from a compact space `P` induces a
continuous map `U × P ⟶ |F|_X` over `U` preserving barycentric weights. -/
private theorem exists_realSectionToRel {X : TopCat.{u}} {B : Set (Opens X)}
    {V : Type u} [LinearOrder V] {F : Bᵒᵖ ⥤ SSet.{u}}
    (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)) [Mono ι]
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    (U : B) {P : Type v} [TopologicalSpace P] [CompactSpace P]
    (s : C(P, |F.obj (op U)|)) :
    ∃ φ : C(U.1 × P, RelativeRealization.Space F),
      (∀ z, RelativeRealization.base F (φ z) = z.1.1) ∧
      (∀ z, relWeights ι (φ z) = orderedRealWeights V (toTop.map (ι.app (op U)) (s z.2))) := by
  classical
  let K := F.obj (op U)
  let j : K ⟶ orderedSimplex V := ι.app (op U)
  have : Mono j := inferInstance
  let ePos := Equiv.ofBijective _ (bijective_positive_realizationPoint K)
  let cellOf : |K| → K.N := fun z ↦ (ePos.symm z).1
  let φFun (z : U.1 × P) : RelativeRealization.Space F :=
    let sw := ePos.symm (s z.2)
    RelativeRealization.ι F U ⦋sw.1.dim⦌ sw.1.simplex (z.1, sw.2.1)
  have hBase : ∀ z, RelativeRealization.base F (φFun z) = z.1.1 := fun _ ↦ rfl
  have hWeights : ∀ z, relWeights ι (φFun z) =
      orderedRealWeights V (toTop.map j (s z.2)) := by
    intro z
    let sw := ePos.symm (s z.2)
    have hsp : realizationPoint sw.1.simplex sw.2.1 = s z.2 := ePos.apply_symm_apply (s z.2)
    rw [← hsp, realizationPoint_naturality, orderedRealWeights_realizationPoint]
    rfl
  have hFin : (cellOf '' Set.range s).Finite :=
    finite_cells_of_isCompact j (isCompact_range s.continuous)
  let Cells := (cellOf '' Set.range s)
  have : Finite Cells := hFin.to_subtype
  let closedSet (c : Cells) : Set (U.1 × P) :=
    { z | s z.2 ∈ Set.range (realizationPoint c.1.simplex) }
  have hClosed : ∀ c : Cells, IsClosed (closedSet c) := by
    intro c
    have : T2Space |K| := t2Space_realization K
    have hComp : IsCompact (Set.range (realizationPoint c.1.simplex)) :=
      isCompact_range (continuous_realizationPoint c.1.simplex)
    exact hComp.isClosed.preimage (s.continuous.comp continuous_snd)
  have hCover : ∀ z : U.1 × P, ∃ c : Cells, z ∈ closedSet c := by
    intro z
    let c : Cells := ⟨cellOf (s z.2), ⟨s z.2, ⟨z.2, rfl⟩, rfl⟩⟩
    refine ⟨c, ?_⟩
    exact ⟨(ePos.symm (s z.2)).2.1, ePos.apply_symm_apply (s z.2)⟩
  have hContOn : ∀ c : Cells, ContinuousOn φFun (closedSet c) := by
    intro c
    have hStrict : StrictMono (orderedSimplexEquiv ⦋c.1.dim⦌ (j.app (op ⦋c.1.dim⦌) c.1.simplex)) :=
      strictMono_of_nonDegenerate_mono j ⟨c.1.simplex, c.1.nonDegenerate⟩
    have hInj : Function.Injective (realizationPoint c.1.simplex) := by
      intro w₁ w₂ hw
      have h1 := congrArg (fun z : |K| ↦ orderedRealWeights V (toTop.map j z)) hw
      rw [realizationPoint_naturality, realizationPoint_naturality,
        orderedRealWeights_realizationPoint, orderedRealWeights_realizationPoint] at h1
      apply StdSimplex.weights_inj.1; ext i
      have h2 := congrArg (fun u : StdSimplex ℝ V ↦
        u.weights (orderedSimplexEquiv ⦋c.1.dim⦌ (j.app (op ⦋c.1.dim⦌) c.1.simplex) i)) h1
      rw [StdSimplex.weights_map, StdSimplex.weights_map,
        mapDomain_apply_eq_sum, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp), Finsupp.sum_fintype _ _ (by intro _; simp)] at h2
      simpa [hStrict.injective.eq_iff] using h2
    have : T2Space |K| := t2Space_realization K
    have hEmb : Topology.IsClosedEmbedding (realizationPoint c.1.simplex) :=
      (continuous_realizationPoint c.1.simplex).isClosedEmbedding hInj
    let liftW (z : closedSet c) : StdSimplex ℝ (Fin (c.1.dim + 1)) :=
      Classical.choose z.2
    have hLiftSpec : ∀ z : closedSet c, realizationPoint c.1.simplex (liftW z) = s z.1.2 :=
      fun z ↦ Classical.choose_spec z.2
    have hLiftCont : Continuous liftW := by
      rw [hEmb.isInducing.continuous_iff]
      exact (s.continuous.comp (continuous_snd.comp continuous_subtype_val)).congr
        fun z ↦ (hLiftSpec z).symm
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqOn : (closedSet c).domRestrict φFun =
        fun z : closedSet c ↦ RelativeRealization.ι F U ⦋c.1.dim⦌ c.1.simplex (z.1.1, liftW z) := by
      funext z
      apply relSpace_ext ι hInter2
      · exact hBase z.1
      · change relWeights ι (φFun z.1) = _
        rw [hWeights z.1, ← hLiftSpec z, realizationPoint_naturality,
          orderedRealWeights_realizationPoint, relWeights_ι]
        rfl
    rw [hEqOn]
    exact (RelativeRealization.ι F U ⦋c.1.dim⦌ c.1.simplex).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk hLiftCont)
  exact ⟨⟨φFun, continuous_of_finite_closed_cover closedSet hClosed hCover φFun hContOn⟩,
    hBase, hWeights⟩

/-- Canonical natural transformation `Sing |F| ⟶ Sing_X |F|_X` for any cellular subpresheaf
`ι : F ⟶ const (orderedSimplex V)` over a basis closed under binary intersections. -/
private def singRealToRelSing {X : TopCat.{u}} {B : Set (Opens X)}
    {V : Type u} [LinearOrder V] {F : Bᵒᵖ ⥤ SSet.{u}}
    (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)) [Mono ι]
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) :
    (F ⋙ SSet.toTop ⋙ TopCat.toSSet) ⟶
      relativeSingularBasisPresheaf B (RelativeRealization.obj F) where
  app U :=
    { app m := ↾fun s ↦
        let sCont : C(StdSimplex ℝ (Fin (m.unop.len + 1)), |F.obj U|) :=
          TopCat.toSSetObjEquiv |F.obj U| m s
        let h := exists_realSectionToRel ι hInter2 U.unop sCont
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      naturality {m n} f := by
        apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; ext ⟨y, t⟩
        let sCont := TopCat.toSSetObjEquiv |F.obj U| m s
        let fsCont := TopCat.toSSetObjEquiv |F.obj U| n ((TopCat.toSSet.obj |F.obj U|).map f s)
        have hfs : fsCont t = sCont (t.map f.unop.toOrderHom) :=
          TopCat.toSSetObjEquiv_naturality_apply f.unop s t
        apply relSpace_ext ι hInter2
        · exact ((Classical.choose_spec (exists_realSectionToRel ι hInter2 U.unop fsCont)).1 (y, t)).trans
            ((Classical.choose_spec (exists_realSectionToRel ι hInter2 U.unop sCont)).1
              (y, t.map f.unop.toOrderHom)).symm
        · exact ((Classical.choose_spec (exists_realSectionToRel ι hInter2 U.unop fsCont)).2 (y, t)).trans
            ((congrArg (fun z ↦ orderedRealWeights V (toTop.map (ι.app U) z)) hfs).trans
              ((Classical.choose_spec (exists_realSectionToRel ι hInter2 U.unop sCont)).2
                (y, t.map f.unop.toOrderHom)).symm) }
  naturality {U W} k := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext ⟨y, t⟩
    let sCont := TopCat.toSSetObjEquiv |F.obj U| m s
    let ksCont := TopCat.toSSetObjEquiv |F.obj W| m ((TopCat.toSSet.map (toTop.map (F.map k))).app m s)
    have hks : ksCont t = toTop.map (F.map k) (sCont t) := rfl
    apply relSpace_ext ι hInter2
    · exact ((Classical.choose_spec (exists_realSectionToRel ι hInter2 W.unop ksCont)).1 (y, t)).trans
        ((Classical.choose_spec (exists_realSectionToRel ι hInter2 U.unop sCont)).1
          (⟨y.1, leOfHom k.unop y.2⟩, t)).symm
    · change relWeights ι ((Classical.choose (exists_realSectionToRel ι hInter2 W.unop ksCont)) (y, t)) =
        relWeights ι ((Classical.choose (exists_realSectionToRel ι hInter2 U.unop sCont))
          (⟨y.1, leOfHom k.unop y.2⟩, t))
      rw [(Classical.choose_spec (exists_realSectionToRel ι hInter2 W.unop ksCont)).2 (y, t),
        (Classical.choose_spec (exists_realSectionToRel ι hInter2 U.unop sCont)).2
          (⟨y.1, leOfHom k.unop y.2⟩, t),
        hks, ← toTop.map_comp_apply, ι.naturality k]
      rfl

/-- `singRealToRelSing` factors the adjunction unit `(relativeRealizationAdjunction X B).unit.app F`
through `Functor.whiskerLeft F sSetTopAdj.unit : F ⟶ Sing |F|`. -/
private theorem whiskerLeft_unit_comp_singRealToRelSing {X : TopCat.{u}} {B : Set (Opens X)}
    {V : Type u} [LinearOrder V] {F : Bᵒᵖ ⥤ SSet.{u}}
    (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)) [Mono ι]
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    Functor.whiskerLeft F sSetTopAdj.unit ≫ singRealToRelSing ι hInter2 =
      (relativeRealizationAdjunction X B).unit.app F := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  apply NatTrans.ext; funext U; rcases U with ⟨U⟩
  apply NatTrans.ext; funext m; rcases m with ⟨m⟩
  apply ConcreteCategory.hom_ext; intro a
  apply Subtype.ext; ext ⟨y, t⟩
  let sCont := TopCat.toSSetObjEquiv |F.obj (op U)| (op m)
    ((sSetTopAdj.unit.app (F.obj (op U))).app (op m) a)
  have hsCont : sCont t = realizationPoint a t := by
    have h := realizationPoint_homEquiv_apply (𝟙 |F.obj (op U)|) a t
    simpa [sCont, Adjunction.homEquiv_unit] using h.symm
  have hRhs : (((RelativeRealization.homEquiv F (RelativeRealization.obj F)
      (𝟙 (RelativeRealization.obj F))).app (op U)).app (op m) a).val (y, t) =
      RelativeRealization.ι F U m a (y, t) :=
    RelativeRealization.homEquiv_apply F (RelativeRealization.obj F)
      (𝟙 (RelativeRealization.obj F)) U m a (y, t)
  change (Classical.choose (exists_realSectionToRel ι hInter2 U sCont)) (y, t) =
    (((RelativeRealization.homEquiv F (RelativeRealization.obj F)
      (𝟙 (RelativeRealization.obj F))).app (op U)).app (op m) a).val (y, t)
  rw [hRhs]
  apply relSpace_ext ι hInter2
  · exact (Classical.choose_spec (exists_realSectionToRel ι hInter2 U sCont)).1 (y, t)
  · rw [(Classical.choose_spec (exists_realSectionToRel ι hInter2 U sCont)).2 (y, t),
      hsCont, realizationPoint_naturality, orderedRealWeights_realizationPoint, relWeights_ι]
    rfl

/-- Given a finite set `V₀ : Finset V`, an open `W : B`, and a continuous map
`b : C(P, StdSimplex ℝ V₀)` whose support at every point `p : P` lies in `F(W)`, there exists a
unique continuous map `ψ : C(P, |F(W)|)` realizing the exact barycentric weights `b p`. -/
private theorem exists_finiteTargetToReal {X : TopCat.{u}} {B : Set (Opens X)}
    {V : Type u} [LinearOrder V] {F : Bᵒᵖ ⥤ SSet.{u}}
    (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)) [Mono ι]
    (W : B) {P : Type v} [TopologicalSpace P]
    {V₀ : Finset V} (b : C(P, StdSimplex ℝ V₀))
    (hb : ∀ p : P, orderedSubSimplex ((b p).weights.support.image Subtype.val) ≤
      Subcomplex.range (ι.app (op W))) :
    ∃ ψ : C(P, |F.obj (op W)|),
      ∀ p : P, orderedRealWeights V (toTop.map (ι.app (op W)) (ψ p)) =
        (b p).map Subtype.val := by
  classical
  let K := F.obj (op W)
  let j : K ⟶ orderedSimplex V := ι.app (op W)
  have : Mono j := inferInstance
  let ValidT := { T : Finset V₀ // T.Nonempty ∧
    orderedSubSimplex (T.image Subtype.val) ≤ Subcomplex.range j }
  have : Finite ValidT := Subtype.finite
  let simplexPair (T : ValidT) :
      { x : K _⦋T.1.card - 1⦌ //
        let hcard : T.1.card = (T.1.card - 1) + 1 := by have := Finset.card_pos.2 T.2.1; omega
        let S : Finset V := T.1.image Subtype.val
        let eS := S.orderIsoOfFin ((Finset.card_image_of_injective T.1 Subtype.val_injective).trans hcard)
        j.app (op ⦋T.1.card - 1⦌) x =
          (orderedSimplexEquiv ⦋T.1.card - 1⦌).symm ⟨fun i ↦ (eS i).1, fun _ _ h ↦ eS.monotone h⟩ } := by
    have hcard : T.1.card = (T.1.card - 1) + 1 := by have := Finset.card_pos.2 T.2.1; omega
    let S : Finset V := T.1.image Subtype.val
    have hScard : S.card = T.1.card := Finset.card_image_of_injective T.1 Subtype.val_injective
    let eS := S.orderIsoOfFin (hScard.trans hcard)
    let ordS : (orderedSimplex V) _⦋T.1.card - 1⦌ :=
      (orderedSimplexEquiv ⦋T.1.card - 1⦌).symm ⟨fun i ↦ (eS i).1, fun _ _ h ↦ eS.monotone h⟩
    have hmem : ordS ∈ (orderedSubSimplex S).obj (op ⦋T.1.card - 1⦌) :=
      (mem_orderedSubSimplex_iff S ordS).2 fun i ↦ by
        rw [Equiv.apply_symm_apply]; exact (eS i).2
    have hex := T.2.2 (op ⦋T.1.card - 1⦌) hmem
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let simplexOf (T : ValidT) : K _⦋T.1.card - 1⦌ := (simplexPair T).1
  have hSimplexVerts (T : ValidT) :
      let hcard : T.1.card = (T.1.card - 1) + 1 := by have := Finset.card_pos.2 T.2.1; omega
      let S : Finset V := T.1.image Subtype.val
      let eS := S.orderIsoOfFin ((Finset.card_image_of_injective T.1 Subtype.val_injective).trans hcard)
      orderedSimplexEquiv ⦋T.1.card - 1⦌ (j.app (op ⦋T.1.card - 1⦌) (simplexOf T)) =
        ⟨fun i ↦ (eS i).1, fun _ _ h ↦ eS.monotone h⟩ := by
    dsimp only [simplexOf]
    rw [(simplexPair T).2, Equiv.apply_symm_apply]
  let closedSet (T : ValidT) : Set P := { p | ∀ v : V₀, v ∉ T.1 → (b p).weights v = 0 }
  have hClosed : ∀ T : ValidT, IsClosed (closedSet T) := by
    intro T
    have hEq : closedSet T = ⋂ (v : V₀) (_ : v ∉ T.1),
        (fun p : P ↦ (b p).weights v) ⁻¹' {0} := by
      ext p; simp [closedSet]
    rw [hEq]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage ((StdSimplex.continuous_weights_apply ℝ v).comp b.continuous)
  have hCover : ∀ p : P, ∃ T : ValidT, p ∈ closedSet T := by
    intro p
    let T0 : Finset V₀ := (b p).weights.support
    have hT0ne : T0.Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      have htot := (b p).total; rw [Finsupp.sum] at htot
      change ∑ v ∈ T0, (b p).weights v = 1 at htot
      rw [hE, Finset.sum_empty] at htot; exact zero_ne_one htot
    refine ⟨⟨T0, hT0ne, hb p⟩, fun v hv ↦ Finsupp.notMem_support_iff.1 hv⟩
  let liftV (T : ValidT) (i : Fin ((T.1.card - 1) + 1)) : V₀ :=
    let hcard : T.1.card = (T.1.card - 1) + 1 := by have := Finset.card_pos.2 T.2.1; omega
    let S : Finset V := T.1.image Subtype.val
    let eS := S.orderIsoOfFin ((Finset.card_image_of_injective T.1 Subtype.val_injective).trans hcard)
    ⟨(eS i).1, by obtain ⟨v, _, hv⟩ := Finset.mem_image.1 (eS i).2; exact hv ▸ v.2⟩
  let wMap (T : ValidT) (p : closedSet T) : StdSimplex ℝ (Fin ((T.1.card - 1) + 1)) := by
    have hcard : T.1.card = (T.1.card - 1) + 1 := by have := Finset.card_pos.2 T.2.1; omega
    let S : Finset V := T.1.image Subtype.val
    let eS := S.orderIsoOfFin ((Finset.card_image_of_injective T.1 Subtype.val_injective).trans hcard)
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (b p.1).weights (liftV T i)),
      fun i ↦ (b p.1).nonneg _, ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ i : Fin ((T.1.card - 1) + 1), (b p.1).weights (liftV T i) = 1
    have htot := (b p.1).total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
    rw [← htot]
    have hSubSum : ∑ v ∈ T.1, (b p.1).weights v = ∑ v : V₀, (b p.1).weights v :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ p.2 v hv
    rw [← hSubSum]
    refine Finset.sum_bij (fun i _ ↦ liftV T i) ?_ ?_ ?_ ?_
    · intro i _
      obtain ⟨v, hvT, hv⟩ := Finset.mem_image.1 (eS i).2
      convert hvT using 1; exact Subtype.ext hv.symm
    · intro i₁ _ i₂ _ h
      exact eS.injective (Subtype.ext (congrArg (fun u : V₀ ↦ u.1) h))
    · intro v hvT
      have hvS : v.1 ∈ S := Finset.mem_image_of_mem Subtype.val hvT
      refine ⟨eS.symm ⟨v.1, hvS⟩, Finset.mem_univ _, ?_⟩
      exact Subtype.ext (congrArg (fun u : S ↦ u.1) (eS.apply_symm_apply ⟨v.1, hvS⟩))
    · intro _ _; rfl
  let chart (T : ValidT) : C(closedSet T, |K|) :=
    have hwCont : Continuous (wMap T) := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
      apply continuous_pi; intro i
      exact (StdSimplex.continuous_weights_apply ℝ (liftV T i)).comp (b.continuous.comp continuous_subtype_val)
    ⟨fun p ↦ realizationPoint (simplexOf T) (wMap T p),
      (continuous_realizationPoint (simplexOf T)).comp hwCont⟩
  have hChartWeights (T : ValidT) (p : closedSet T) :
      orderedRealWeights V (toTop.map j (chart T p)) = (b p.1).map Subtype.val := by
    change orderedRealWeights V (toTop.map j (realizationPoint (simplexOf T) (wMap T p))) =
      (b p.1).map Subtype.val
    rw [realizationPoint_naturality, orderedRealWeights_realizationPoint, hSimplexVerts T]
    apply StdSimplex.weights_inj.1; ext w
    rw [StdSimplex.weights_map, StdSimplex.weights_map,
      mapDomain_apply_eq_sum, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]),
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
    have hcard : T.1.card = (T.1.card - 1) + 1 := by have := Finset.card_pos.2 T.2.1; omega
    let S : Finset V := T.1.image Subtype.val
    let eS := S.orderIsoOfFin ((Finset.card_image_of_injective T.1 Subtype.val_injective).trans hcard)
    have hR : ∑ v : V₀, (if v.1 = w then (b p.1).weights v else 0) =
        ∑ v ∈ T.1, (if v.1 = w then (b p.1).weights v else 0) :=
      (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by simp [p.2 v hv]).symm
    rw [hR]
    change ∑ i : Fin ((T.1.card - 1) + 1),
        (if (liftV T i).1 = w then (b p.1).weights (liftV T i) else 0) =
      ∑ v ∈ T.1, (if v.1 = w then (b p.1).weights v else 0)
    refine Finset.sum_bij (fun i _ ↦ liftV T i) ?_ ?_ ?_ ?_
    · intro i _
      obtain ⟨v, hvT, hv⟩ := Finset.mem_image.1 (eS i).2
      convert hvT using 1; exact Subtype.ext hv.symm
    · intro i₁ _ i₂ _ h
      exact eS.injective (Subtype.ext (congrArg (fun u : V₀ ↦ u.1) h))
    · intro v hvT
      have hvS : v.1 ∈ S := Finset.mem_image_of_mem Subtype.val hvT
      refine ⟨eS.symm ⟨v.1, hvS⟩, Finset.mem_univ _, ?_⟩
      exact Subtype.ext (congrArg (fun u : S ↦ u.1) (eS.apply_symm_apply ⟨v.1, hvS⟩))
    · intro _ _; rfl
  let ψFun (p : P) : |K| :=
    let T := Classical.choose (hCover p)
    chart T ⟨p, Classical.choose_spec (hCover p)⟩
  have hψWeights : ∀ p : P, orderedRealWeights V (toTop.map j (ψFun p)) = (b p).map Subtype.val :=
    fun p ↦ hChartWeights _ _
  have hψCont : Continuous ψFun := by
    apply continuous_of_finite_closed_cover closedSet hClosed hCover ψFun
    intro T
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (closedSet T).domRestrict ψFun = chart T := by
      funext p
      apply injective_orderedRealWeights_comp j
      exact (hψWeights p.1).trans (hChartWeights T p).symm
    rw [hEq]
    exact (chart T).continuous
  exact ⟨⟨ψFun, hψCont⟩, hψWeights⟩

end RealizationBridge

end CellularRealizationGeometry

section CellularSheafification

open MonoidalClosed

private theorem kanComplex_coveringNerveEval {B : Type u} [SemilatticeInf B]
    {J : Type u} [LinearOrder J] (s : J → B) (G : Bᵒᵖ ⥤ SSet.{u})
    (hG : ∀ W, (G.obj W).KanComplex) :
    (coveringNerveEval G s).KanComplex := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  suffices hFib : Fibration (terminal.from (coveringNerveEval G s)) by
    exact (isFibrant_iff (coveringNerveEval G s)).2 hFib
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ g hg
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hg
  rcases hg with ⟨n, ⟨k⟩⟩
  have hP : IsCofibrant (coveringNervePresheaf s) := isCofibrant_coveringNerve s
  have hAnod : anodyneExtensions Λ[n + 1, k].ι := SSet.anodyneExtensions.horn_ι k
  have hTrivFib : trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) (cotensorPrecomp Λ[n + 1, k].ι G) := by
    rw [trivialFibrations, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
      projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    have hV : ∀ W : Bᵒᵖ, (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre Λ[n + 1, k].ι).app (G.obj W)) := by
      intro W
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨m⟩
      constructor
      intro a b sq
      have : (G.obj W).KanComplex := hG W
      have : Fibration (terminal.from (G.obj W)) :=
        (isFibrant_iff (G.obj W)).1 (inferInstance : IsFibrant (G.obj W))
      let U : ((Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u})).Subcomplex :=
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd Λ[n + 1, k]
      have hPush := Subcomplex.unionProd.isPushout (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) Λ[n + 1, k]
      let f₁ : (Δ[m] : SSet.{u}) ⊗ (Λ[n + 1, k] : SSet.{u}) ⟶ G.obj W :=
        (β_ (Δ[m] : SSet.{u}) (Λ[n + 1, k] : SSet.{u})).hom ≫ uncurry b
      let f₂ : (∂Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ G.obj W :=
        (β_ (∂Δ[m] : SSet.{u}) (Δ[n + 1] : SSet.{u})).hom ≫ uncurry a
      have hComm : ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ▷ (Λ[n + 1, k] : SSet.{u})) ≫ f₁ =
          ((∂Δ[m] : SSet.{u}) ◁ Λ[n + 1, k].ι) ≫ f₂ := by
        dsimp only [f₁, f₂]
        rw [BraidedCategory.braiding_naturality_left_assoc,
          BraidedCategory.braiding_naturality_right_assoc]
        have hEq : curry ((Λ[n + 1, k] : SSet.{u}) ◁ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫
            uncurry b) = curry (Λ[n + 1, k].ι ▷ (∂Δ[m] : SSet.{u}) ≫ uncurry a) := by
          rw [curry_natural_left, curry_uncurry, ← curry_pre_app, curry_uncurry]
          exact sq.w.symm
        have hUn : (Λ[n + 1, k] : SSet.{u}) ◁ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ uncurry b =
            Λ[n + 1, k].ι ▷ (∂Δ[m] : SSet.{u}) ≫ uncurry a := by
          have := congrArg uncurry hEq
          simpa only [uncurry_curry] using this
        exact congrArg ((β_ (∂Δ[m] : SSet.{u}) (Λ[n + 1, k] : SSet.{u})).hom ≫ ·) hUn
      let topMap : (U : SSet.{u}) ⟶ G.obj W := hPush.desc f₁ f₂ hComm
      have hAnodU : anodyneExtensions U.ι :=
        SSet.anodyneExtensions_unionProd_ι ∂Δ[m] Λ[n + 1, k] hAnod
      have : HasLiftingProperty U.ι (terminal.from (G.obj W)) :=
        hAnodU _ (HomotopicalAlgebra.mem_fibrations (terminal.from (G.obj W)))
      have hSqU : CommSq topMap U.ι (terminal.from (G.obj W)) (terminal.from _) :=
        ⟨terminalIsTerminal.hom_ext _ _⟩
      obtain ⟨fill⟩ := (HasLiftingProperty.sq_hasLift hSqU).exists_lift
      let l : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[n + 1] : SSet.{u})).obj (G.obj W) :=
        curry ((β_ (Δ[n + 1] : SSet.{u}) (Δ[m] : SSet.{u})).hom ≫ fill.l)
      refine ⟨⟨l, ?_, ?_⟩⟩
      · have hUn : uncurry ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ l) = uncurry a := by
          dsimp only [l]
          rw [uncurry_natural_left, uncurry_curry,
            BraidedCategory.braiding_naturality_right_assoc]
          have h2 : Subcomplex.unionProd.ι₂ ∂Δ[m] Λ[n + 1, k] ≫ U.ι ≫ fill.l =
              Subcomplex.unionProd.ι₂ ∂Δ[m] Λ[n + 1, k] ≫ topMap := by
            rw [fill.fac_left]
          rw [Subcomplex.unionProd.ι₂_ι_assoc, hPush.inr_desc] at h2
          change (β_ (Δ[n + 1] : SSet.{u}) (∂Δ[m] : SSet.{u})).hom ≫
              ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ▷ (Δ[n + 1] : SSet.{u}) ≫ fill.l) = uncurry a
          rw [h2]
          dsimp only [f₂]
          rw [SymmetricCategory.symmetry_assoc]
        have hC := congrArg curry hUn
        simpa only [curry_uncurry] using hC
      · have hUn : uncurry (l ≫ (MonoidalClosed.pre Λ[n + 1, k].ι).app (G.obj W)) = uncurry b := by
          dsimp only [l]
          rw [uncurry_pre_app, uncurry_curry, BraidedCategory.braiding_naturality_left_assoc]
          have h1 : Subcomplex.unionProd.ι₁ ∂Δ[m] Λ[n + 1, k] ≫ U.ι ≫ fill.l =
              Subcomplex.unionProd.ι₁ ∂Δ[m] Λ[n + 1, k] ≫ topMap := by
            rw [fill.fac_left]
          rw [Subcomplex.unionProd.ι₁_ι_assoc, hPush.inl_desc] at h1
          change (β_ (Λ[n + 1, k] : SSet.{u}) (Δ[m] : SSet.{u})).hom ≫
              (((Δ[m] : SSet.{u}) ◁ Λ[n + 1, k].ι) ≫ fill.l) = uncurry b
          rw [h1]
          dsimp only [f₁]
          rw [SymmetricCategory.symmetry_assoc]
        have hC := congrArg curry hUn
        simpa only [curry_uncurry] using hC
    refine ⟨fun W ↦ antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hV W), fun W ↦ ?_⟩
    have : Fibration ((cotensorPrecomp Λ[n + 1, k].ι G).app W) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hV W))
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (hV W)
  have hCof : cofibrations (Bᵒᵖ ⥤ SSet.{u}) (initial.to (coveringNervePresheaf s)) :=
    (cofibration_iff _).1 ((isCofibrant_iff (coveringNervePresheaf s)).1 hP)
  rw [← trivialFibrations_llp] at hCof
  have := hCof _ hTrivFib
  constructor
  intro a b _
  let eL := mappingCotensorEquiv (coveringNervePresheaf s) G Λ[n + 1, k]
  let eD := mappingCotensorEquiv (coveringNervePresheaf s) G Δ[n + 1]
  have sq' : CommSq (initial.to _) (initial.to (coveringNervePresheaf s))
      (cotensorPrecomp Λ[n + 1, k].ι G) (eL a) := ⟨initial.hom_ext _ _⟩
  let l : Δ[n + 1] ⟶ coveringNerveEval G s := eD.symm sq'.lift
  refine ⟨⟨l, ?_, terminalIsTerminal.hom_ext _ _⟩⟩
  apply eL.injective
  change mappingCotensorEquiv (coveringNervePresheaf s) G Λ[n + 1, k] (Λ[n + 1, k].ι ≫ eD.symm sq'.lift) =
    eL a
  rw [mappingCotensorEquiv_parameter, Equiv.apply_symm_apply]
  exact sq'.fac_right

private def coveringNerveEval_postcomp {B : Type u} [Preorder B]
    {J : Type u} [LinearOrder J] (s : J → B) {G₁ G₂ : Bᵒᵖ ⥤ SSet.{u}} (η : G₁ ⟶ G₂) :
    coveringNerveEval G₁ s ⟶ coveringNerveEval G₂ s where
  app n := ↾fun α ↦ α ≫ η
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro α
    exact (Category.assoc (presheafTensorMapRight (coveringNervePresheaf s)
      (stdSimplex.map f.unop)) α η).symm

private theorem coveringNerveRestriction_comp_postcomp {B : Type u} [Preorder B]
    {J : Type u} [LinearOrder J] {s : J → B} {U : B} (hs : ∀ i, s i ≤ U)
    {G₁ G₂ : Bᵒᵖ ⥤ SSet.{u}} (η : G₁ ⟶ G₂) :
    η.app (op U) ≫ coveringNerveRestriction G₂ hs =
      coveringNerveRestriction G₁ hs ≫ coveringNerveEval_postcomp s η := by
  apply NatTrans.ext; funext n; rcases n with ⟨n⟩
  apply ConcreteCategory.hom_ext; intro a
  apply NatTrans.ext; funext W; rcases W with ⟨W⟩
  apply NatTrans.ext; funext m; rcases m with ⟨m⟩
  apply ConcreteCategory.hom_ext; rintro ⟨u, c⟩
  have hWU : W ≤ U := (orderedSimplexEquiv m u 0).2.trans (hs (orderedSimplexEquiv m u 0).1)
  change ((G₂.map (homOfLE hWU).op).app (op m))
      ((SSet.yonedaEquiv.symm ((η.app (op U)).app (op n) a)).app (op m) c) =
    (η.app (op W)).app (op m)
      (((G₁.map (homOfLE hWU).op).app (op m)) ((SSet.yonedaEquiv.symm a).app (op m) c))
  rw [SSet.yonedaEquiv_symm_app, SSet.yonedaEquiv_symm_app]
  have h1 : (G₂.obj (op U)).map (stdSimplex.objEquiv c).op ((η.app (op U)).app (op n) a) =
      (η.app (op U)).app (op m) ((G₁.obj (op U)).map (stdSimplex.objEquiv c).op a) :=
    ((η.app (op U)).naturality_apply (stdSimplex.objEquiv c).op a).symm
  rw [h1]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality (homOfLE hWU).op) (op m))
    ((G₁.obj (op U)).map (stdSimplex.objEquiv c).op a)).symm

private theorem simplicialPresheafMappingHomEquiv_postcomp {B : Type u} [Preorder B]
    {J : Type u} [LinearOrder J] (s : J → B) {G₁ G₂ : Bᵒᵖ ⥤ SSet.{u}} (η : G₁ ⟶ G₂)
    (K : SSet.{u}) (a : K ⟶ coveringNerveEval G₁ s) :
    simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) G₂ K
        (a ≫ coveringNerveEval_postcomp s η) =
      simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) G₁ K a ≫ η :=
  rfl

private theorem simplicialPresheafMappingHomEquiv_comp_coveringNerveRestriction
    {B : Type u} [Preorder B]
    {J : Type u} [LinearOrder J] {s : J → B} {U : B} (hs : ∀ i, s i ≤ U)
    (G : Bᵒᵖ ⥤ SSet.{u}) {K : SSet.{u}} (a : K ⟶ G.obj (op U))
    (W : B) (m : SimplexCategory)
    (u : ((coveringNervePresheaf s).obj (op W)).obj (op m)) (α : K.obj (op m)) :
    ((simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) G K
      (a ≫ coveringNerveRestriction G hs)).app
        (op W)).app (op m) (u, α) =
      (G.map (homOfLE ((orderedSimplexEquiv m u 0).2.trans
        (hs (orderedSimplexEquiv m u 0).1))).op).app (op m) (a.app (op m) α) := by
  change (G.map (homOfLE _).op).app (op m)
    ((SSet.yonedaEquiv.symm (a.app (op m) α)).app (op m) (simplexId (op m))) = _
  rw [SSet.yonedaEquiv_symm_app_id]

/-- **Cellular case of HTT Lemma 7.1.4.2.** For a subpresheaf
`ι : F ⟶ const (orderedSimplex V)` over a finite-intersection basis `B` of paracompact opens of a
Hausdorff space `X`, if every nonempty finite subset `V₀ : Finset V` admits a greatest open of
support in `B` and `Sing(|F|)` is a sheaf on `B`, then the comparison map
`Sing(|F(U)|) ⟶ Sing_X(|F|_X)(U)` is a weak homotopy equivalence for every `U : B`. -/
private theorem simplicialGeometricWeakEquivalences_singRealToRelSing_cellular
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    {V : Type u} [LinearOrder V] {F : Bᵒᵖ ⥤ SSet.{u}}
    (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)) [Mono ι]
    (hSupp : ∀ V₀ : Finset V, V₀.Nonempty →
      ∃ U : B, ∀ U' : B, U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U')))
    (hSheaf :
      letI := basisOpensSemilatticeInf hInter
      IsSimplicialPresheafSheaf (basisOpensCover (B := B)) (F ⋙ SSet.toTop ⋙ TopCat.toSSet)) :
    ∀ U : B, simplicialGeometricWeakEquivalences ((singRealToRelSing ι hInter2).app (op U)) := by
  classical
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  intro U
  let F_sing : Bᵒᵖ ⥤ SSet.{u} := F ⋙ SSet.toTop ⋙ TopCat.toSSet
  let R_sing : Bᵒᵖ ⥤ SSet.{u} := relativeSingularBasisPresheaf B (RelativeRealization.obj F)
  let η : F_sing ⟶ R_sing := singRealToRelSing ι hInter2
  have hKanF : ∀ W : Bᵒᵖ, (F_sing.obj W).KanComplex := fun W ↦ singularSet_kanComplex _
  have hKanR : ∀ W : Bᵒᵖ, (R_sing.obj W).KanComplex := fun W ↦
    relativeSingularSet_kanComplex (RelativeRealization.obj F) W.unop.1
  have : (F_sing.obj (op U)).KanComplex := hKanF (op U)
  have : (R_sing.obj (op U)).KanComplex := hKanR (op U)
  have hSheafR : IsSimplicialPresheafSheaf (basisOpensCover (B := B)) R_sing :=
    isSimplicialPresheafSheaf_relativeSingular hBasis hInter hParacompact (RelativeRealization.obj F)
  apply simplicialGeometricWeakEquivalences_of_local_cylinder_lifting (η.app (op U))
  intro n f g hfg
  let g_s : RelativeSingularSimplex (RelativeRealization.obj F) U.1 ⦋n⦌ := SSet.yonedaEquiv g
  -- Step 1: For every `x : U.1`, build a basis open `s x ≤ U`, finite vertex set `V_x`,
  -- open cover `W_x` of `StdSimplex ℝ (Fin (n + 1))`, and subordinate partition of unity `ρ_x`.
  let Δn := StdSimplex ℝ (Fin (n + 1))
  have : T2Space Δn := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  have : CompactSpace Δn := StdSimplex.compactSpace ℝ (Fin (n + 1))
  have : ParacompactSpace Δn := paracompact_of_compact
  have hLocal : ∀ x : U.1,
      ∃ (Ux : B) (hUx : Ux ≤ U) (_hx : x.1 ∈ Ux.1) (Vx : Finset V) (Wx : Vx → Set Δn),
        (∀ v, IsOpen (Wx v)) ∧
        (⋃ v, Wx v) = Set.univ ∧
        (∀ (v : Vx) (z : Δn), z ∈ Wx v → ∀ y : Ux.1,
          0 < (relWeights ι (g_s.val (⟨y.1, hUx y.2⟩, z))).weights v.1) := by
    intro x
    have hPoint : ∀ z : Δn, ∃ (v : V) (O₁ : Set U.1) (O₂ : Set Δn),
        IsOpen O₁ ∧ IsOpen O₂ ∧ x ∈ O₁ ∧ z ∈ O₂ ∧
        ∀ y ∈ O₁, ∀ w ∈ O₂, 0 < (relWeights ι (g_s.val (y, w))).weights v := by
      intro z
      have htot := (relWeights ι (g_s.val (x, z))).total
      have hne : (relWeights ι (g_s.val (x, z))).weights.support.Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        rw [Finsupp.sum, hE, Finset.sum_empty] at htot
        exact zero_ne_one htot
      obtain ⟨v, hv⟩ := hne
      have hpos : 0 < (relWeights ι (g_s.val (x, z))).weights v :=
        lt_of_le_of_ne ((relWeights ι (g_s.val (x, z))).nonneg v)
          (Ne.symm (Finsupp.mem_support_iff.1 hv))
      have hOpen : IsOpen ((fun q : U.1 × Δn ↦ (relWeights ι (g_s.val q)).weights v) ⁻¹' Set.Ioi 0) :=
        isOpen_Ioi.preimage ((continuous_relWeight ι v).comp g_s.val.continuous)
      obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hzO₂, hSub⟩ :=
        isOpen_prod_iff.1 hOpen x z hpos
      exact ⟨v, O₁, O₂, hO₁, hO₂, hxO₁, hzO₂, fun y hy w hw ↦ hSub ⟨hy, hw⟩⟩
    choose vOf O₁ O₂ hO₁ hO₂ hxO₁ hzO₂ hPos using hPoint
    obtain ⟨tFin, htCov⟩ := isCompact_univ.elim_finite_subcover O₂ hO₂
      (fun z _ ↦ Set.mem_iUnion.2 ⟨z, hzO₂ z⟩)
    let Uopen : Set X := Subtype.val '' (⋂ z ∈ tFin, O₁ z)
    have hUopen_open : IsOpen Uopen :=
      U.1.isOpen.isOpenMap_subtype_val _ (isOpen_biInter_finset fun z _ ↦ hO₁ z)
    have hxUopen : x.1 ∈ Uopen := ⟨x, Set.mem_iInter₂.2 fun z _ ↦ hxO₁ z, rfl⟩
    obtain ⟨_, ⟨Ux, rfl⟩, hxUx, hUxSub⟩ := hBasis.exists_subset_of_mem_open hxUopen hUopen_open
    have hUxU : Ux ≤ U := fun y hy ↦ by
      obtain ⟨⟨y', hy'⟩, _, rfl⟩ := hUxSub hy
      exact hy'
    let Vx : Finset V := tFin.image vOf
    let Wx (v : Vx) : Set Δn := ⋃ (z : tFin) (_ : vOf z.1 = v.1), O₂ z.1
    refine ⟨Ux, hUxU, hxUx, Vx, Wx,
      fun v ↦ isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ hO₂ z.1, ?_, ?_⟩
    · ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Wx]
      have hz := htCov (Set.mem_univ z)
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨z₀, hz₀t, hzO₂'⟩ := hz
      exact ⟨⟨vOf z₀, Finset.mem_image_of_mem vOf hz₀t⟩, ⟨z₀, hz₀t⟩, rfl, hzO₂'⟩
    · intro v z hzv y
      simp only [Wx, Set.mem_iUnion, exists_prop] at hzv
      obtain ⟨⟨z₀, hz₀t⟩, hvEq, hzO₂'⟩ := hzv
      obtain ⟨y', hy'Inter, hy'Eq⟩ := hUxSub y.2
      have hy'O₁ : y' ∈ O₁ z₀ := Set.mem_iInter₂.1 hy'Inter z₀ hz₀t
      have hySub : (⟨y.1, hUxU y.2⟩ : U.1) = y' := Subtype.ext hy'Eq.symm
      rw [hySub, ← hvEq]
      exact hPos z₀ y' hy'O₁ z hzO₂'
  choose s hs hxS Vof Wof hWopen hWcov hWpos using hLocal
  have hPU : ∀ x : U.1, ∃ ρ : PartitionOfUnity (Vof x) Δn,
      ∀ v : Vof x, tsupport (ρ v) ⊆ Wof x v := fun x ↦ by
    obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := Δn) isClosed_univ
      (Wof x) (hWopen x) (hWcov x).ge
    exact ⟨ρ, fun v ↦ hρ v⟩
  choose ρ hρSub using hPU
  -- Step 2: Set up the covering-nerve comparison square `(A', B', r₁, r₂, p')`.
  let : LinearOrder U.1 := linearOrderOfSTO WellOrderingRel
  let S : Set B := Set.ofPred fun W : B ↦ ∃ x : U.1, W ≤ s x
  have hS : IsLowerSet S := fun _ _ hle ⟨x, hx⟩ ↦ ⟨x, hle.trans hx⟩
  have hSU : ∀ W ∈ S, W ≤ U := fun _ ⟨x, hx⟩ ↦ hx.trans (hs x)
  have hGen : GeneratesCoveringSieve s S := fun _ ↦ Iff.rfl
  have hCov : basisOpensCover U S := fun x ↦ ⟨s x, ⟨x, le_rfl⟩, hxS x⟩
  let A' : SSet.{u} := simplicialPresheafMappingSpace (coveringNervePresheaf s) F_sing
  let B' : SSet.{u} := simplicialPresheafMappingSpace (coveringNervePresheaf s) R_sing
  have hKanA' : A'.KanComplex := kanComplex_coveringNerveEval s F_sing hKanF
  have hKanB' : B'.KanComplex := kanComplex_coveringNerveEval s R_sing hKanR
  let r₁ : F_sing.obj (op U) ⟶ A' := coveringNerveRestriction F_sing hs
  let r₂ : R_sing.obj (op U) ⟶ B' := coveringNerveRestriction R_sing hs
  let p' : A' ⟶ B' := coveringNerveEval_postcomp s η
  have hSqComm : η.app (op U) ≫ r₂ = r₁ ≫ p' := coveringNerveRestriction_comp_postcomp hs η
  have hr₁ : simplicialGeometricWeakEquivalences r₁ :=
    (isLocalAtCoveringSieve_iff_coveringNerveRestriction F_sing hKanF hS hSU hGen).1
      (hSheaf U S hS hSU hCov)
  have hr₂ : simplicialGeometricWeakEquivalences r₂ :=
    (isLocalAtCoveringSieve_iff_coveringNerveRestriction R_sing hKanR hS hSU hGen).1
      (hSheafR U S hS hSU hCov)
  -- Step 3: Barycentric target map `bTarget u σ` on any `(W, m, u, σ)`.
  let targetWeight {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V) : ℝ :=
    ∑ j : Fin (m.len + 1),
      t.weights j *
        if hv : v ∈ Vof (orderedSimplexEquiv m u j).1 then
          ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩ (t.map (stdSimplex.objEquiv σ).toOrderHom)
        else 0
  let Vu {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m)) : Finset V :=
    Finset.univ.biUnion fun j : Fin (m.len + 1) ↦ Vof (orderedSimplexEquiv m u j).1
  have hTargetWeight_zero_of_notMem {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) {v : V} (hv : v ∉ Vu u) :
      targetWeight u σ t v = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hvj : v ∉ Vof (orderedSimplexEquiv m u j).1 := fun h ↦
      hv (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h⟩)
    simp [hvj]
  have hTargetWeight_nonneg {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V) :
      0 ≤ targetWeight u σ t v := by
    apply Finset.sum_nonneg; intro j _
    apply mul_nonneg (t.nonneg j)
    split_ifs with hv
    · exact (ρ _).nonneg ⟨v, hv⟩ _
    · exact le_rfl
  have hTargetWeight_sum {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) :
      ∑ v : Vu u, targetWeight u σ t v.1 = 1 := by
    simp only [targetWeight]
    rw [Finset.sum_comm]
    calc ∑ j : Fin (m.len + 1), ∑ v : Vu u, t.weights j *
            (if hv : v.1 ∈ Vof (orderedSimplexEquiv m u j).1 then
              ρ (orderedSimplexEquiv m u j).1 ⟨v.1, hv⟩ (t.map (stdSimplex.objEquiv σ).toOrderHom)
            else 0)
        = ∑ j : Fin (m.len + 1), t.weights j * 1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          let xj := (orderedSimplexEquiv m u j).1
          have hSum1 : ∑ v : Vof xj, ρ xj v (t.map (stdSimplex.objEquiv σ).toOrderHom) = 1 := by
            have := (ρ xj).sum_eq_one (Set.mem_univ (t.map (stdSimplex.objEquiv σ).toOrderHom))
            rwa [finsum_eq_sum_of_fintype] at this
          rw [← hSum1]
          let gFun : V → ℝ := fun w ↦
            if hv : w ∈ Vof xj then
              ρ xj ⟨w, hv⟩ (t.map (stdSimplex.objEquiv σ).toOrderHom)
            else 0
          calc ∑ v : Vu u, gFun v.1
              = ∑ v ∈ Vu u, gFun v := Finset.sum_coe_sort (Vu u) gFun
            _ = ∑ v ∈ Vof xj, gFun v := by
                symm
                refine Finset.sum_subset
                  (Finset.subset_biUnion_of_mem (fun k : Fin (m.len + 1) ↦
                    Vof (orderedSimplexEquiv m u k).1) (Finset.mem_univ j)) ?_
                intro w _ hw
                simp [gFun, hw]
            _ = ∑ v : Vof xj, gFun v.1 := (Finset.sum_coe_sort (Vof xj) gFun).symm
            _ = ∑ v : Vof xj, ρ xj v (t.map (stdSimplex.objEquiv σ).toOrderHom) := by
                refine Finset.sum_congr rfl fun v _ ↦ by simp [gFun, v.2]
      _ = 1 := by
          simp only [mul_one]
          have := t.total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
  have hTargetWeight_cont {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m)) (v : V) :
      Continuous (fun t : StdSimplex ℝ (Fin (m.len + 1)) ↦ targetWeight u σ t v) := by
    let term (j : Fin (m.len + 1)) (t : StdSimplex ℝ (Fin (m.len + 1))) : ℝ :=
      t.weights j *
        if hv : v ∈ Vof (orderedSimplexEquiv m u j).1 then
          ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩ (t.map (stdSimplex.objEquiv σ).toOrderHom)
        else 0
    have hterm : ∀ j, Continuous (term j) := fun j ↦ by
      refine (StdSimplex.continuous_weights_apply ℝ j).mul ?_
      by_cases hv : v ∈ Vof (orderedSimplexEquiv m u j).1
      · simp only [hv, ↓reduceDIte]
        exact (ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩).continuous.comp
          (StdSimplex.continuous_map ℝ (stdSimplex.objEquiv σ).toOrderHom)
      · simp only [hv, ↓reduceDIte]
        exact continuous_const
    change Continuous (fun t : StdSimplex ℝ (Fin (m.len + 1)) ↦ ∑ j ∈ Finset.univ, term j t)
    refine Finset.induction_on (Finset.univ : Finset (Fin (m.len + 1)))
      (by simpa using (continuous_const : Continuous (fun _ : StdSimplex ℝ (Fin (m.len + 1)) ↦ (0 : ℝ))))
      (fun a sFin ha hsFin ↦ ?_)
    exact ((hterm a).add hsFin).congr fun t ↦ (Finset.sum_insert (f := fun j ↦ term j t) ha).symm
  have hTargetWeight_pos {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V)
      (hpos : 0 < targetWeight u σ t v) :
      ∃ j : Fin (m.len + 1), ∃ hv : v ∈ Vof (orderedSimplexEquiv m u j).1,
        t.map (stdSimplex.objEquiv σ).toOrderHom ∈
          tsupport (ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩) := by
    by_contra hAll
    push Not at hAll
    have hZero : targetWeight u σ t v = 0 := by
      apply Finset.sum_eq_zero; intro j _
      by_cases hv : v ∈ Vof (orderedSimplexEquiv m u j).1
      · simp only [hv, ↓reduceDIte]
        have hNotMem := hAll j hv
        have hZeroρ : ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩
            (t.map (stdSimplex.objEquiv σ).toOrderHom) = 0 :=
          image_eq_zero_of_notMem_tsupport hNotMem
        rw [hZeroρ, mul_zero]
      · simp [hv]
    linarith
  have hTargetWeight_map {W : B} {m' m : SimplexCategory} (θ : m' ⟶ m)
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t' : StdSimplex ℝ (Fin (m'.len + 1))) (v : V) :
      targetWeight (((coveringNervePresheaf s).obj (op W)).map θ.op u)
          ((Δ[n] : SSet.{u}).map θ.op σ) t' v =
        targetWeight u σ (t'.map θ.toOrderHom) v := by
    let term (j : Fin (m.len + 1)) : ℝ :=
      if hv : v ∈ Vof (orderedSimplexEquiv m u j).1 then
        ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩
          ((t'.map θ.toOrderHom).map (stdSimplex.objEquiv σ).toOrderHom)
      else 0
    have hMapσ : t'.map (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map θ.op σ)).toOrderHom =
        (t'.map θ.toOrderHom).map (stdSimplex.objEquiv σ).toOrderHom := by
      rw [StdSimplex.map_map]; rfl
    have hLhs : targetWeight (((coveringNervePresheaf s).obj (op W)).map θ.op u)
        ((Δ[n] : SSet.{u}).map θ.op σ) t' v =
        ∑ k : Fin (m'.len + 1), t'.weights k * term (θ.toOrderHom k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hMapσ]
      rfl
    rw [hLhs]
    change ∑ k : Fin (m'.len + 1), t'.weights k * term (θ.toOrderHom k) =
      ∑ j : Fin (m.len + 1), (t'.map θ.toOrderHom).weights j * term j
    have hRhs : ∀ j : Fin (m.len + 1), (t'.map θ.toOrderHom).weights j * term j =
        ∑ k : Fin (m'.len + 1), if θ.toOrderHom k = j then t'.weights k * term j else 0 := by
      intro j
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    simp_rw [hRhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hWU_of_u {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m)) : W ≤ U :=
    (orderedSimplexEquiv m u 0).2.trans (hs (orderedSimplexEquiv m u 0).1)
  have hSupport_of_pos_g {W : B} (hWU : W ≤ U) (z : Δn) {S₀ : Finset V} (hS₀ : S₀.Nonempty)
      (hPos : ∀ v ∈ S₀, ∀ y : W.1,
        0 < (relWeights ι (g_s.val (⟨y.1, hWU y.2⟩, z))).weights v) :
      orderedSubSimplex S₀ ≤ Subcomplex.range (ι.app (op W)) := by
    obtain ⟨Wmax, hWmax⟩ := hSupp S₀ hS₀
    refine (hWmax W).1 ?_
    intro y hy
    have hMem := base_mem_support_of_pos_weights ι hWmax
      (g_s.val (⟨y, hWU hy⟩, z)) (fun v hv ↦ hPos v hv ⟨y, hy⟩)
    have hBase : RelativeRealization.base F (g_s.val (⟨y, hWU hy⟩, z)) = y :=
      g_s.property (⟨y, hWU hy⟩, z)
    rwa [hBase] at hMem
  let bTarget {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m)) : C(StdSimplex ℝ (Fin (m.len + 1)), StdSimplex ℝ (Vu u)) :=
    { toFun := fun t ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun v : Vu u ↦ targetWeight u σ t v.1),
          fun v ↦ hTargetWeight_nonneg u σ t v.1,
          by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            exact hTargetWeight_sum u σ t⟩
      continuous_toFun := by
        rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Vu u)).continuous_iff]
        exact continuous_pi fun v ↦ hTargetWeight_cont u σ v.1 }
  have hbTarget_map {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V) :
      ((bTarget u σ t).map Subtype.val).weights v = targetWeight u σ t v := by
    rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
    by_cases hv : v ∈ Vu u
    · change ∑ w : Vu u, (if w.1 = v then targetWeight u σ t w.1 else 0) = _
      rw [Finset.sum_eq_single (⟨v, hv⟩ : Vu u)]
      · simp
      · intro w _ hw; simp [show w.1 ≠ v from fun h ↦ hw (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hTargetWeight_zero_of_notMem u σ t hv]
      apply Finset.sum_eq_zero; intro w _
      simp [show w.1 ≠ v from fun h ↦ hv (h ▸ w.2)]
  -- Step 4: Construct `Ψ_top : presheafTensor (coveringNervePresheaf s) Δ[n] ⟶ F_sing`.
  have hTopExists : ∀ (W : B) (m : SimplexCategory)
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m)),
      ∃ ψ : C(StdSimplex ℝ (Fin (m.len + 1)), |F.obj (op W)|),
        ∀ (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V),
          (orderedRealWeights V (toTop.map (ι.app (op W)) (ψ t))).weights v =
            targetWeight u σ t v := by
    intro W m u σ
    obtain ⟨ψ, hψ⟩ := exists_finiteTargetToReal ι W (bTarget u σ) (fun t ↦ by
      have hne : ((bTarget u σ t).weights.support.image Subtype.val).Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hE
        have htot := (bTarget u σ t).total
        rw [Finsupp.sum, hE, Finset.sum_empty] at htot
        exact zero_ne_one htot
      refine hSupport_of_pos_g (hWU_of_u u) (t.map (stdSimplex.objEquiv σ).toOrderHom) hne ?_
      intro v hv y
      obtain ⟨w, hwSupp, rfl⟩ := Finset.mem_image.1 hv
      have hpos : 0 < targetWeight u σ t w.1 :=
        lt_of_le_of_ne (hTargetWeight_nonneg u σ t w.1)
          (Ne.symm (Finsupp.mem_support_iff.1 hwSupp))
      obtain ⟨j, hvj, hjMem⟩ := hTargetWeight_pos u σ t w.1 hpos
      have hW_le_sj : W ≤ s (orderedSimplexEquiv m u j).1 := (orderedSimplexEquiv m u j).2
      exact hWpos (orderedSimplexEquiv m u j).1 ⟨w.1, hvj⟩
        (t.map (stdSimplex.objEquiv σ).toOrderHom)
        (hρSub _ ⟨w.1, hvj⟩ hjMem) ⟨y.1, hW_le_sj y.2⟩)
    exact ⟨ψ, fun t v ↦ by rw [hψ t, hbTarget_map]⟩
  let Ψ_top : presheafTensor (coveringNervePresheaf s) (Δ[n] : SSet.{u}) ⟶ F_sing :=
    { app W :=
        { app m := ↾fun p ↦
            (TopCat.toSSetObjEquiv |F.obj W| m).symm
              (Classical.choose (hTopExists W.unop m.unop p.1 p.2))
          naturality m m' θ := by
            apply ConcreteCategory.hom_ext; rintro ⟨u, σ⟩
            apply (TopCat.toSSetObjEquiv |F.obj W| m').injective
            ext t'
            apply injective_orderedRealWeights_comp (ι.app W)
            apply StdSimplex.weights_inj.1; ext v
            change (orderedRealWeights V (toTop.map (ι.app W)
                (Classical.choose (hTopExists W.unop m'.unop _ _) t'))).weights v =
              (orderedRealWeights V (toTop.map (ι.app W)
                (Classical.choose (hTopExists W.unop m.unop u σ) (t'.map θ.unop.toOrderHom)))).weights v
            rw [(Classical.choose_spec (hTopExists W.unop m'.unop _ _)) t' v,
              (Classical.choose_spec (hTopExists W.unop m.unop u σ)) _ v]
            exact hTargetWeight_map θ.unop u σ t' v }
      naturality W₂ W₁ k := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨u, σ⟩
        apply (TopCat.toSSetObjEquiv |F.obj W₁| m).injective
        ext t
        apply injective_orderedRealWeights_comp (ι.app W₁)
        apply StdSimplex.weights_inj.1; ext v
        have hNat : toTop.map (F.map k) ≫ toTop.map (ι.app W₁) = toTop.map (ι.app W₂) := by
          rw [← toTop.map_comp, ι.naturality k]; exact congrArg toTop.map (Category.comp_id _)
        change (orderedRealWeights V (toTop.map (ι.app W₁)
            (Classical.choose (hTopExists W₁.unop m.unop _ σ) t))).weights v =
          (orderedRealWeights V ((toTop.map (F.map k) ≫ toTop.map (ι.app W₁))
            (Classical.choose (hTopExists W₂.unop m.unop u σ) t))).weights v
        rw [hNat, (Classical.choose_spec (hTopExists W₁.unop m.unop _ σ)) t v,
          (Classical.choose_spec (hTopExists W₂.unop m.unop u σ)) t v]
        rfl }
  -- Step 5: Helper comparing `f` and `g_s` on `∂Δ[n]`.
  have hBoundaryWeights : ∀ (m : SimplexCategory)
      (σb : (∂Δ[n] : SSet.{u}).obj (op m))
      (y : U.1) (t : StdSimplex ℝ (Fin (m.len + 1))),
      relWeights ι (g_s.val (y, t.map (stdSimplex.objEquiv ((∂Δ[n]).ι.app (op m) σb)).toOrderHom)) =
        orderedRealWeights V (toTop.map (ι.app (op U))
          (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb) t)) := by
    intro m σb y t
    have hfgm := ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op m)) σb
    have hVal : ((η.app (op U)).app (op m) (f.app (op m) σb)).val (y, t) =
        (g.app (op m) ((∂Δ[n]).ι.app (op m) σb)).val (y, t) :=
      congrArg (fun a : RelativeSingularSimplex (RelativeRealization.obj F) U.1 m ↦
        a.val (y, t)) hfgm
    have hRhs : ((g.app (op m) ((∂Δ[n]).ι.app (op m) σb)).val (y, t)) =
        g_s.val (y, t.map (stdSimplex.objEquiv ((∂Δ[n]).ι.app (op m) σb)).toOrderHom) := by
      have hgEq : g = SSet.yonedaEquiv.symm g_s := (SSet.yonedaEquiv.symm_apply_apply g).symm
      rw [hgEq, SSet.yonedaEquiv_symm_app]
      rfl
    rw [← hRhs, ← hVal]
    exact (Classical.choose_spec (exists_realSectionToRel ι hInter2 U
      (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb)))).2 (y, t)
  -- Step 6: Construct `Ψ_side : presheafTensor (coveringNervePresheaf s) (∂Δ[n] ⊗ Δ[1]) ⟶ F_sing`.
  let sideWeight {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σb : (∂Δ[n] : SSet.{u}).obj (op m))
      (τ : (Δ[1] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V) : ℝ :=
    (1 - (parameter τ t : ℝ)) *
        (orderedRealWeights V (toTop.map (ι.app (op U))
          (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb) t))).weights v +
      (parameter τ t : ℝ) * targetWeight u ((∂Δ[n]).ι.app (op m) σb) t v
  have hSideExists : ∀ (W : B) (m : SimplexCategory)
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σb : (∂Δ[n] : SSet.{u}).obj (op m))
      (τ : (Δ[1] : SSet.{u}).obj (op m)),
      ∃ ψ : C(StdSimplex ℝ (Fin (m.len + 1)), |F.obj (op W)|),
        ∀ (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V),
          (orderedRealWeights V (toTop.map (ι.app (op W)) (ψ t))).weights v =
            sideWeight u σb τ t v := by
    intro W m u σb τ
    let σ := (∂Δ[n]).ι.app (op m) σb
    let f_σ : C(StdSimplex ℝ (Fin (m.len + 1)), |F.obj (op U)|) :=
      TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb)
    -- Finite vertex set `Vf` covering the compact image `Set.range f_σ ⊆ |F(U)|`.
    have : CompactSpace (StdSimplex ℝ (Fin (m.len + 1))) :=
      StdSimplex.compactSpace ℝ (Fin (m.len + 1))
    have hCompImg : IsCompact (Set.range f_σ) := isCompact_range f_σ.continuous
    let ePos := Equiv.ofBijective _ (bijective_positive_realizationPoint (F.obj (op U)))
    let cellOf : |F.obj (op U)| → (F.obj (op U)).N := fun z ↦ (ePos.symm z).1
    have hFinCells : (cellOf '' Set.range f_σ).Finite :=
      finite_cells_of_isCompact (ι.app (op U)) hCompImg
    let Vf : Finset V :=
      hFinCells.toFinset.biUnion fun c ↦
        Finset.univ.image (orderedSimplexEquiv ⦋c.dim⦌
          (((ι.app (op U)).app (op ⦋c.dim⦌)) c.simplex))
    have hVfSupp : ∀ t, (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights.support ⊆ Vf := by
      intro t v hv
      have hcell : cellOf (f_σ t) ∈ hFinCells.toFinset :=
        hFinCells.mem_toFinset.2 ⟨f_σ t, Set.mem_range_self t, rfl⟩
      let c := cellOf (f_σ t)
      let w := (ePos.symm (f_σ t)).2
      have hpt : realizationPoint c.simplex w.1 = f_σ t := ePos.apply_symm_apply (f_σ t)
      rw [← hpt, realizationPoint_naturality, orderedRealWeights_realizationPoint,
        StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i ↦ w.1.nonneg i)] at hv
      refine Finset.mem_biUnion.2 ⟨c, hcell, ?_⟩
      exact Finset.image_subset_image (Finset.subset_univ _) hv
    let Vside : Finset V := Vf ∪ Vu u
    have hSideZero : ∀ t, ∀ v ∉ Vside, sideWeight u σb τ t v = 0 := by
      intro t v hv
      have hv1 : v ∉ Vf := fun h ↦ hv (Finset.mem_union_left _ h)
      have hv2 : v ∉ Vu u := fun h ↦ hv (Finset.mem_union_right _ h)
      have h1 : (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v = 0 :=
        Finsupp.notMem_support_iff.1 (fun h ↦ hv1 (hVfSupp t h))
      have h2 : targetWeight u σ t v = 0 := hTargetWeight_zero_of_notMem u σ t hv2
      dsimp only [sideWeight]
      change (1 - (parameter τ t : ℝ)) *
          (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v +
        (parameter τ t : ℝ) * targetWeight u σ t v = 0
      rw [h1, h2]; ring
    let bSide : C(StdSimplex ℝ (Fin (m.len + 1)), StdSimplex ℝ Vside) :=
      { toFun := fun t ↦
          ⟨Finsupp.equivFunOnFinite.symm (fun v : Vside ↦ sideWeight u σb τ t v.1),
            fun v ↦ add_nonneg
              (mul_nonneg (sub_nonneg.2 (parameter τ t).2.2)
                ((orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).nonneg v.1))
              (mul_nonneg (parameter τ t).2.1 (hTargetWeight_nonneg u σ t v.1)),
            by
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
              change ∑ v : Vside, sideWeight u σb τ t v.1 = 1
              simp only [sideWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hS1 : ∑ v : Vside,
                  (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v.1 = 1 := by
                rw [Finset.sum_coe_sort Vside (fun v ↦
                  (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v)]
                have hSub : (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights.support ⊆
                    Vside := (hVfSupp t).trans Finset.subset_union_left
                rw [← Finset.sum_subset hSub (fun v _ hv ↦ Finsupp.notMem_support_iff.1 hv)]
                exact (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).total
              have hS2 : ∑ v : Vside, targetWeight u σ t v.1 = 1 := by
                rw [Finset.sum_coe_sort Vside (fun v ↦ targetWeight u σ t v),
                  ← Finset.sum_subset Finset.subset_union_right
                    (fun v _ hv ↦ hTargetWeight_zero_of_notMem u σ t hv),
                  ← Finset.sum_coe_sort (Vu u) (fun v ↦ targetWeight u σ t v)]
                exact hTargetWeight_sum u σ t
              change (1 - (parameter τ t : ℝ)) * _ + (parameter τ t : ℝ) * _ = 1
              rw [hS1, hS2]; ring⟩
        continuous_toFun := by
          rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ Vside).continuous_iff]
          refine continuous_pi fun v ↦ ?_
          have hP : Continuous (fun t ↦ (parameter τ t : ℝ)) :=
            continuous_subtype_val.comp (parameter τ).continuous
          have hF : Continuous (fun t ↦
              (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v.1) :=
            (StdSimplex.continuous_weights_apply ℝ v.1).comp
              ((orderedRealWeights V).continuous.comp
                ((toTop.map (ι.app (op U))).hom.continuous.comp f_σ.continuous))
          exact ((continuous_const.sub hP).mul hF).add (hP.mul (hTargetWeight_cont u σ v.1)) }
    have hbSide_map : ∀ t v, ((bSide t).map Subtype.val).weights v = sideWeight u σb τ t v := by
      intro t v
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
      by_cases hv : v ∈ Vside
      · change ∑ w : Vside, (if w.1 = v then sideWeight u σb τ t w.1 else 0) = _
        rw [Finset.sum_eq_single (⟨v, hv⟩ : Vside)]
        · simp
        · intro w _ hw; simp [show w.1 ≠ v from fun h ↦ hw (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hSideZero t v hv]
        apply Finset.sum_eq_zero; intro w _
        simp [show w.1 ≠ v from fun h ↦ hv (h ▸ w.2)]
    obtain ⟨ψ, hψ⟩ := exists_finiteTargetToReal ι W bSide (fun t ↦ by
      have hne : ((bSide t).weights.support.image Subtype.val).Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hE
        have htot := (bSide t).total
        rw [Finsupp.sum, hE, Finset.sum_empty] at htot
        exact zero_ne_one htot
      refine hSupport_of_pos_g (hWU_of_u u) (t.map (stdSimplex.objEquiv σ).toOrderHom) hne ?_
      intro v hv y
      obtain ⟨w, hwSupp, rfl⟩ := Finset.mem_image.1 hv
      have hpos : 0 < sideWeight u σb τ t w.1 :=
        lt_of_le_of_ne ((bSide t).nonneg w) (Ne.symm (Finsupp.mem_support_iff.1 hwSupp))
      by_cases h1 : 0 < (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights w.1
      · rw [hBoundaryWeights m σb ⟨y.1, hWU_of_u u y.2⟩ t]
        exact h1
      · have h1zero : (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights w.1 = 0 :=
          le_antisymm (le_of_not_gt h1)
            ((orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).nonneg w.1)
        have h2pos : 0 < targetWeight u σ t w.1 := by
          by_contra h2le
          have h2zero : targetWeight u σ t w.1 = 0 :=
            le_antisymm (le_of_not_gt h2le) (hTargetWeight_nonneg u σ t w.1)
          have hsz : sideWeight u σb τ t w.1 = 0 := by
            dsimp only [sideWeight]
            change (1 - (parameter τ t : ℝ)) *
                (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights w.1 +
              (parameter τ t : ℝ) * targetWeight u σ t w.1 = 0
            rw [h1zero, h2zero]; ring
          linarith
        obtain ⟨j, hvj, hjMem⟩ := hTargetWeight_pos u σ t w.1 h2pos
        have hW_le_sj : W ≤ s (orderedSimplexEquiv m u j).1 := (orderedSimplexEquiv m u j).2
        exact hWpos (orderedSimplexEquiv m u j).1 ⟨w.1, hvj⟩
          (t.map (stdSimplex.objEquiv σ).toOrderHom)
          (hρSub _ ⟨w.1, hvj⟩ hjMem) ⟨y.1, hW_le_sj y.2⟩)
    exact ⟨ψ, fun t v ↦ by rw [hψ t, hbSide_map]⟩
  let Ψ_side : presheafTensor (coveringNervePresheaf s) ((∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶
      F_sing :=
    { app W :=
        { app m := ↾fun p ↦
            (TopCat.toSSetObjEquiv |F.obj W| m).symm
              (Classical.choose (hSideExists W.unop m.unop p.1 p.2.1 p.2.2))
          naturality m m' θ := by
            rcases W with ⟨W⟩; rcases m with ⟨m⟩; rcases m' with ⟨m'⟩; rcases θ with ⟨θ⟩
            apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σb, τ⟩⟩
            apply (TopCat.toSSetObjEquiv |F.obj (op W)| (op m')).injective
            ext t'
            apply injective_orderedRealWeights_comp (ι.app (op W))
            apply StdSimplex.weights_inj.1; ext v
            change (orderedRealWeights V (toTop.map (ι.app (op W))
                (Classical.choose (hSideExists W m' _ _ _) t'))).weights v =
              (orderedRealWeights V (toTop.map (ι.app (op W))
                (Classical.choose (hSideExists W m u σb τ)
                  (t'.map θ.toOrderHom)))).weights v
            rw [(Classical.choose_spec (hSideExists W m' _ _ _)) t' v,
              (Classical.choose_spec (hSideExists W m u σb τ)) _ v]
            dsimp only [sideWeight]
            have hP : parameter ((Δ[1] : SSet.{u}).map θ.op τ) t' =
                parameter τ (t'.map θ.toOrderHom) := parameter_map θ τ t'
            have hF : TopCat.toSSetObjEquiv |F.obj (op U)| (op m')
                (f.app (op m') ((∂Δ[n] : SSet.{u}).map θ.op σb)) t' =
                TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb)
                  (t'.map θ.toOrderHom) := by
              rw [f.naturality_apply θ.op σb]; rfl
            have hI : (∂Δ[n]).ι.app (op m') ((∂Δ[n] : SSet.{u}).map θ.op σb) =
                (Δ[n] : SSet.{u}).map θ.op ((∂Δ[n]).ι.app (op m) σb) :=
              (∂Δ[n]).ι.naturality_apply θ.op σb
            change (1 - (parameter ((Δ[1] : SSet.{u}).map θ.op τ) t' : ℝ)) *
                (orderedRealWeights V (toTop.map (ι.app (op U))
                  (TopCat.toSSetObjEquiv |F.obj (op U)| (op m')
                    (f.app (op m') ((∂Δ[n] : SSet.{u}).map θ.op σb)) t'))).weights v +
              (parameter ((Δ[1] : SSet.{u}).map θ.op τ) t' : ℝ) *
                targetWeight (((coveringNervePresheaf s).obj (op W)).map θ.op u)
                  ((∂Δ[n]).ι.app (op m') ((∂Δ[n] : SSet.{u}).map θ.op σb)) t' v =
              (1 - (parameter τ (t'.map θ.toOrderHom) : ℝ)) *
                (orderedRealWeights V (toTop.map (ι.app (op U))
                  (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb)
                    (t'.map θ.toOrderHom)))).weights v +
              (parameter τ (t'.map θ.toOrderHom) : ℝ) *
                targetWeight u ((∂Δ[n]).ι.app (op m) σb) (t'.map θ.toOrderHom) v
            rw [hP, hF, hI, hTargetWeight_map θ u ((∂Δ[n]).ι.app (op m) σb) t' v] }
      naturality W₂ W₁ k := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σb, τ⟩⟩
        apply (TopCat.toSSetObjEquiv |F.obj W₁| m).injective
        ext t
        apply injective_orderedRealWeights_comp (ι.app W₁)
        apply StdSimplex.weights_inj.1; ext v
        have hNat : toTop.map (F.map k) ≫ toTop.map (ι.app W₁) = toTop.map (ι.app W₂) := by
          rw [← toTop.map_comp, ι.naturality k]; exact congrArg toTop.map (Category.comp_id _)
        change (orderedRealWeights V (toTop.map (ι.app W₁)
            (Classical.choose (hSideExists W₁.unop m.unop _ σb τ) t))).weights v =
          (orderedRealWeights V ((toTop.map (F.map k) ≫ toTop.map (ι.app W₁))
            (Classical.choose (hSideExists W₂.unop m.unop u σb τ) t))).weights v
        rw [hNat, (Classical.choose_spec (hSideExists W₁.unop m.unop _ σb τ)) t v,
          (Classical.choose_spec (hSideExists W₂.unop m.unop u σb τ)) t v]
        rfl }
  -- Step 7: Construct `Ψ_G : presheafTensor (coveringNervePresheaf s) (Δ[n] ⊗ Δ[1]) ⟶ R_sing`
  -- using the universal straight-line homotopy `exists_straightHomotopy`.
  have hGExists : ∀ (W : B) (m : SimplexCategory)
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (τ : (Δ[1] : SSet.{u}).obj (op m)),
      ∃ h : RelativeSingularSimplex (RelativeRealization.obj F) W.1 m,
        ∀ (y : W.1) (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V),
          (relWeights ι (h.val (y, t))).weights v =
            (1 - (parameter τ t : ℝ)) *
                (relWeights ι (g_s.val (⟨y.1, hWU_of_u u y.2⟩,
                  t.map (stdSimplex.objEquiv σ).toOrderHom))).weights v +
              (parameter τ t : ℝ) * targetWeight u σ t v := by
    intro W m u σ τ
    let P := StdSimplex ℝ (Fin (m.len + 1))
    have : CompactSpace P := StdSimplex.compactSpace ℝ (Fin (m.len + 1))
    have : T2Space P := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m.len + 1))).t2Space
    have : LocallyCompactSpace P := inferInstance
    let C (v : Vu u) : Set P :=
      ⋃ j : Fin (m.len + 1),
        if hv : v.1 ∈ Vof (orderedSimplexEquiv m u j).1 then
          (fun t : P ↦ t.map (stdSimplex.objEquiv σ).toOrderHom) ⁻¹'
            tsupport (ρ (orderedSimplexEquiv m u j).1 ⟨v.1, hv⟩)
        else ∅
    have hCclosed : ∀ v : Vu u, IsClosed (C v) := fun v ↦
      isClosed_iUnion_of_finite fun j ↦ by
        by_cases hv : v.1 ∈ Vof (orderedSimplexEquiv m u j).1
        · simp only [hv, ↓reduceDIte]
          exact (isClosed_tsupport _).preimage
            (StdSimplex.continuous_map ℝ (stdSimplex.objEquiv σ).toOrderHom)
        · simp only [hv, ↓reduceDIte]; exact isClosed_empty
    have hbC : ∀ (v : Vu u) (t : P), 0 < (bTarget u σ t).weights v → t ∈ C v := by
      intro v t hpos
      obtain ⟨j, hvj, hjMem⟩ := hTargetWeight_pos u σ t v.1 hpos
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      simp only [hvj, ↓reduceDIte]
      exact hjMem
    obtain ⟨H, hHbase, hHweights⟩ :=
      exists_straightHomotopy ι hInter2 (bTarget u σ) C hCclosed hbC
    have hInDom : ∀ q : W.1 × P,
        (g_s.val (⟨q.1.1, hWU_of_u u q.1.2⟩, q.2.map (stdSimplex.objEquiv σ).toOrderHom),
          (q.2, parameter τ q.2)) ∈ straightDomain ι C := by
      intro q v hv
      simp only [C, Set.mem_iUnion] at hv
      obtain ⟨j, hj⟩ := hv
      by_cases hvj : v.1 ∈ Vof (orderedSimplexEquiv m u j).1
      · simp only [hvj, ↓reduceDIte, Set.mem_preimage] at hj
        have hW_le_sj : W ≤ s (orderedSimplexEquiv m u j).1 := (orderedSimplexEquiv m u j).2
        exact hWpos (orderedSimplexEquiv m u j).1 ⟨v.1, hvj⟩
          (q.2.map (stdSimplex.objEquiv σ).toOrderHom)
          (hρSub _ ⟨v.1, hvj⟩ hj) ⟨q.1.1, hW_le_sj q.1.2⟩
      · simp only [hvj, ↓reduceDIte] at hj
        exact False.elim hj
    let inDom : C(W.1 × P, straightDomain ι C) :=
      ⟨fun q ↦ ⟨(g_s.val (⟨q.1.1, hWU_of_u u q.1.2⟩, q.2.map (stdSimplex.objEquiv σ).toOrderHom),
          (q.2, parameter τ q.2)), hInDom q⟩,
        Continuous.subtype_mk
          ((g_s.val.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
              ((StdSimplex.continuous_map ℝ (stdSimplex.objEquiv σ).toOrderHom).comp
                continuous_snd))).prodMk
            (continuous_snd.prodMk ((parameter τ).continuous.comp continuous_snd)))
          hInDom⟩
    let hSimp : RelativeSingularSimplex (RelativeRealization.obj F) W.1 m :=
      ⟨H.comp inDom, fun q ↦
        (hHbase (inDom q)).trans (g_s.property _)⟩
    refine ⟨hSimp, fun y t v ↦ ?_⟩
    exact (hHweights (inDom (y, t)) v).trans (by rw [hbTarget_map]; rfl)
  let Ψ_G : presheafTensor (coveringNervePresheaf s) ((Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶
      R_sing :=
    { app W :=
        { app m := ↾fun p ↦ Classical.choose (hGExists W.unop m.unop p.1 p.2.1 p.2.2)
          naturality m m' θ := by
            rcases W with ⟨W⟩; rcases m with ⟨m⟩; rcases m' with ⟨m'⟩; rcases θ with ⟨θ⟩
            apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σ, τ⟩⟩
            apply Subtype.ext; ext ⟨y, t'⟩
            apply relSpace_ext ι hInter2
            · exact ((Classical.choose (hGExists W m' _ _ _)).property (y, t')).trans
                ((Classical.choose (hGExists W m u σ τ)).property
                  (y, t'.map θ.toOrderHom)).symm
            · apply StdSimplex.weights_inj.1; ext v
              change (relWeights ι ((Classical.choose
                  (hGExists W m' (((coveringNervePresheaf s).obj (op W)).map θ.op u)
                    ((Δ[n] : SSet.{u}).map θ.op σ) ((Δ[1] : SSet.{u}).map θ.op τ))).val (y, t'))).weights v =
                (relWeights ι ((Classical.choose (hGExists W m u σ τ)).val
                  (y, t'.map θ.toOrderHom))).weights v
              rw [(Classical.choose_spec (hGExists W m' _ _ _)) y t' v,
                (Classical.choose_spec (hGExists W m u σ τ)) y (t'.map θ.toOrderHom) v]
              have hP : parameter ((Δ[1] : SSet.{u}).map θ.op τ) t' =
                  parameter τ (t'.map θ.toOrderHom) := parameter_map θ τ t'
              have hMapσ : t'.map (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map θ.op σ)).toOrderHom =
                  (t'.map θ.toOrderHom).map (stdSimplex.objEquiv σ).toOrderHom := by
                rw [StdSimplex.map_map]; rfl
              rw [hP, hMapσ, hTargetWeight_map θ u σ t' v] }
      naturality W₂ W₁ k := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σ, τ⟩⟩
        apply Subtype.ext; ext ⟨y, t⟩
        apply relSpace_ext ι hInter2
        · exact ((Classical.choose (hGExists W₁.unop m.unop _ σ τ)).property (y, t)).trans
            ((Classical.choose (hGExists W₂.unop m.unop u σ τ)).property
              (⟨y.1, (leOfHom k.unop) y.2⟩, t)).symm
        · apply StdSimplex.weights_inj.1; ext v
          change (relWeights ι ((Classical.choose
              (hGExists W₁.unop m.unop (((coveringNervePresheaf s).map k).app m u) σ τ)).val
              (y, t))).weights v =
            (relWeights ι ((Classical.choose (hGExists W₂.unop m.unop u σ τ)).val
              (⟨y.1, (leOfHom k.unop) y.2⟩, t))).weights v
          rw [(Classical.choose_spec (hGExists W₁.unop m.unop _ σ τ)) y t v,
            (Classical.choose_spec (hGExists W₂.unop m.unop u σ τ)) ⟨y.1, (leOfHom k.unop) y.2⟩ t v]
          rfl }
  -- Step 8: Transport `Ψ_top`, `Ψ_side`, `Ψ_G` via
  -- `simplicialPresheafMappingHomEquiv` and verify all 5 equations.
  let H_top : (Δ[n] : SSet.{u}) ⟶ A' :=
    (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing Δ[n]).symm Ψ_top
  let H_side : (∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A' :=
    (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing
      ((∂Δ[n] : SSet.{u}) ⊗ Δ[1])).symm Ψ_side
  let G_cyl : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B' :=
    (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
      ((Δ[n] : SSet.{u}) ⊗ Δ[1])).symm Ψ_G
  refine ⟨A', B', hKanA', hKanB', r₁, r₂, p', hSqComm, hr₁, hr₂, H_top, H_side, G_cyl,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `SSet.ι₀ ≫ H_side = f ≫ r₁`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing
      (∂Δ[n] : SSet.{u})).injective
    rw [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, σb⟩
    rw [simplicialPresheafMappingHomEquiv_comp_coveringNerveRestriction hs F_sing f W m u σb]
    apply (TopCat.toSSetObjEquiv |F.obj (op W)| (op m)).injective
    ext t
    apply injective_orderedRealWeights_comp (ι.app (op W))
    apply StdSimplex.weights_inj.1; ext v
    have hNat : toTop.map (F.map (homOfLE (hWU_of_u u)).op) ≫ toTop.map (ι.app (op W)) =
        toTop.map (ι.app (op U)) := by
      rw [← toTop.map_comp, ι.naturality (homOfLE (hWU_of_u u)).op]
      exact congrArg toTop.map (Category.comp_id _)
    change (orderedRealWeights V (toTop.map (ι.app (op W))
        (Classical.choose (hSideExists W m u σb (SSet.ι₀.app (op m) σb).2) t))).weights v =
      (orderedRealWeights V ((toTop.map (F.map (homOfLE (hWU_of_u u)).op) ≫
          toTop.map (ι.app (op W)))
        (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb) t))).weights v
    rw [(Classical.choose_spec (hSideExists W m u σb _)) t v, hNat]
    dsimp only [sideWeight]
    rw [parameter_zero σb t]
    simp
  · -- (2) `SSet.ι₁ ≫ H_side = ∂Δ[n].ι ≫ H_top`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing
      (∂Δ[n] : SSet.{u})).injective
    rw [simplicialPresheafMappingHomEquiv_parameter, simplicialPresheafMappingHomEquiv_parameter,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, σb⟩
    apply (TopCat.toSSetObjEquiv |F.obj (op W)| (op m)).injective
    ext t
    apply injective_orderedRealWeights_comp (ι.app (op W))
    apply StdSimplex.weights_inj.1; ext v
    change (orderedRealWeights V (toTop.map (ι.app (op W))
        (Classical.choose (hSideExists W m u σb (SSet.ι₁.app (op m) σb).2) t))).weights v =
      (orderedRealWeights V (toTop.map (ι.app (op W))
        (Classical.choose (hTopExists W m u ((∂Δ[n]).ι.app (op m) σb)) t))).weights v
    rw [(Classical.choose_spec (hSideExists W m u σb _)) t v,
      (Classical.choose_spec (hTopExists W m u _)) t v]
    dsimp only [sideWeight]
    rw [parameter_one σb t]
    simp
  · -- (3) `SSet.ι₀ ≫ G_cyl = g ≫ r₂`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
      (Δ[n] : SSet.{u})).injective
    rw [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, σ⟩
    rw [simplicialPresheafMappingHomEquiv_comp_coveringNerveRestriction hs R_sing g W m u σ]
    apply Subtype.ext; ext ⟨y, t⟩
    apply relSpace_ext ι hInter2
    · exact ((Classical.choose (hGExists W m u σ _)).property (y, t)).trans
        ((g.app (op m) σ).property (⟨y.1, hWU_of_u u y.2⟩, t)).symm
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights ι ((Classical.choose (hGExists W m u σ (SSet.ι₀.app (op m) σ).2)).val
          (y, t))).weights v = _
      rw [(Classical.choose_spec (hGExists W m u σ _)) y t v]
      rw [parameter_zero σ t]
      have hgEq : g = SSet.yonedaEquiv.symm g_s := (SSet.yonedaEquiv.symm_apply_apply g).symm
      have hgApp : ((R_sing.map (homOfLE (hWU_of_u u)).op).app (op m) (g.app (op m) σ)).val (y, t) =
          g_s.val (⟨y.1, hWU_of_u u y.2⟩, t.map (stdSimplex.objEquiv σ).toOrderHom) := by
        rw [hgEq, SSet.yonedaEquiv_symm_app]; rfl
      rw [hgApp]; simp
  · -- (4) `SSet.ι₁ ≫ G_cyl = H_top ≫ p'`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
      (Δ[n] : SSet.{u})).injective
    rw [simplicialPresheafMappingHomEquiv_parameter]
    change presheafTensorMapRight (coveringNervePresheaf s) SSet.ι₁ ≫
        simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
          ((Δ[n] : SSet.{u}) ⊗ Δ[1]) G_cyl =
      simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing (Δ[n] : SSet.{u}) H_top ≫ η
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, σ⟩
    apply Subtype.ext; ext ⟨y, t⟩
    apply relSpace_ext ι hInter2
    · exact ((Classical.choose (hGExists W m u σ _)).property (y, t)).trans
        (((η.app (op W)).app (op m) _).property (y, t)).symm
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights ι ((Classical.choose (hGExists W m u σ (SSet.ι₁.app (op m) σ).2)).val
          (y, t))).weights v = _
      rw [(Classical.choose_spec (hGExists W m u σ _)) y t v, parameter_one σ t]
      have hηw := (Classical.choose_spec (exists_realSectionToRel ι hInter2 W
        (TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((Ψ_top.app (op W)).app (op m) (u, σ))))).2 (y, t)
      change (1 - (1 : ℝ)) * _ + (1 : ℝ) * targetWeight u σ t v =
        (relWeights ι ((Classical.choose (exists_realSectionToRel ι hInter2 W _)) (y, t))).weights v
      rw [hηw]
      have hEqTop : TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((Ψ_top.app (op W)).app (op m) (u, σ)) t =
          Classical.choose (hTopExists W m u σ) t := by
        change TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((TopCat.toSSetObjEquiv |F.obj (op W)| (op m)).symm
            (Classical.choose (hTopExists W m u σ))) t = _
        rw [Equiv.apply_symm_apply]
      rw [hEqTop, (Classical.choose_spec (hTopExists W m u σ)) t v]
      ring
  · -- (5) `(∂Δ[n].ι ▷ Δ[1]) ≫ G_cyl = H_side ≫ p'`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
      ((∂Δ[n] : SSet.{u}) ⊗ Δ[1])).injective
    rw [simplicialPresheafMappingHomEquiv_parameter]
    change presheafTensorMapRight (coveringNervePresheaf s) ((∂Δ[n]).ι ▷ (Δ[1] : SSet.{u})) ≫
        simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
          ((Δ[n] : SSet.{u}) ⊗ Δ[1]) G_cyl =
      simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing
        ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) H_side ≫ η
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σb, τ⟩⟩
    apply Subtype.ext; ext ⟨y, t⟩
    apply relSpace_ext ι hInter2
    · exact ((Classical.choose (hGExists W m u ((∂Δ[n]).ι.app (op m) σb) τ)).property (y, t)).trans
        (((η.app (op W)).app (op m) _).property (y, t)).symm
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights ι ((Classical.choose
          (hGExists W m u ((∂Δ[n]).ι.app (op m) σb) τ)).val (y, t))).weights v = _
      rw [(Classical.choose_spec (hGExists W m u ((∂Δ[n]).ι.app (op m) σb) τ)) y t v]
      have hηw := (Classical.choose_spec (exists_realSectionToRel ι hInter2 W
        (TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((Ψ_side.app (op W)).app (op m) (u, (σb, τ)))))).2 (y, t)
      change _ =
        (relWeights ι ((Classical.choose (exists_realSectionToRel ι hInter2 W _)) (y, t))).weights v
      rw [hηw]
      have hEqSide : TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((Ψ_side.app (op W)).app (op m) (u, (σb, τ))) t =
          Classical.choose (hSideExists W m u σb τ) t := by
        change TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((TopCat.toSSetObjEquiv |F.obj (op W)| (op m)).symm
            (Classical.choose (hSideExists W m u σb τ))) t = _
        rw [Equiv.apply_symm_apply]
      rw [hEqSide, (Classical.choose_spec (hSideExists W m u σb τ)) t v,
        hBoundaryWeights m σb ⟨y.1, hWU_of_u u y.2⟩ t]

end CellularSheafification

/-! ### Section 4: Homotopy sheaves and projective invariance -/

section HomotopySheaves

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem projectiveWeakEquivalence_app {B : Type u} [Preorder B] {F₁ F₂ : Bᵒᵖ ⥤ SSet.{u}}
    (w : F₁ ⟶ F₂)
    (hw : letI := kanQuillenModelCategory.{u}; letI := projectiveKanQuillenModelCategory Bᵒᵖ;
      WeakEquivalence w) :
    ∀ W : Bᵒᵖ, simplicialGeometricWeakEquivalences (w.app W) := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have h := (weakEquivalence_iff w).1 hw
  rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h

/-- A simplicial presheaf `F : Bᵒᵖ ⥤ SSet.{u}` is a **homotopy sheaf** (HTT Lemma 7.1.4.2) if
some (equivalently, every) objectwise Kan fibrant replacement of `F` satisfies the covering-sieve
locality criterion `IsSimplicialPresheafSheaf` of HTT Corollary 7.1.3.12. -/
@[expose] def IsHomotopySheaf {B : Type u} [Preorder B]
    (covers : B → Set B → Prop) (F : Bᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∃ (G : Bᵒᵖ ⥤ SSet.{u}) (w : F ⟶ G),
    (∀ W, (G.obj W).KanComplex) ∧
    (∀ W, simplicialGeometricWeakEquivalences (w.app W)) ∧
    IsSimplicialPresheafSheaf covers G

/-- A simplicial presheaf `F` is a homotopy sheaf if and only if its canonical Kan fibrant
replacement `Sing(|F|)` satisfies `IsSimplicialPresheafSheaf`. -/
theorem isHomotopySheaf_iff_singReal {B : Type u} [SemilatticeInf B]
    (covers : B → Set B → Prop) (F : Bᵒᵖ ⥤ SSet.{u}) :
    IsHomotopySheaf covers F ↔
      IsSimplicialPresheafSheaf covers (F ⋙ SSet.toTop ⋙ TopCat.toSSet) := by
  let F_sing := F ⋙ SSet.toTop ⋙ TopCat.toSSet
  have hKanF : ∀ W, (F_sing.obj W).KanComplex := fun W ↦ singularSet_kanComplex _
  have hwF : ∀ W, simplicialGeometricWeakEquivalences
      ((Functor.whiskerLeft F sSetTopAdj.unit).app W) :=
    fun W ↦ simplicialGeometricWeakEquivalences_unit (F.obj W)
  constructor
  · rintro ⟨G, w, hG, hw, hSheafG⟩
    let G_sing := G ⋙ SSet.toTop ⋙ TopCat.toSSet
    have hKanG : ∀ W, (G_sing.obj W).KanComplex := fun W ↦ singularSet_kanComplex _
    have hwG : ∀ W, simplicialGeometricWeakEquivalences
        ((Functor.whiskerLeft G sSetTopAdj.unit).app W) :=
      fun W ↦ simplicialGeometricWeakEquivalences_unit (G.obj W)
    have hSheafGsing : IsSimplicialPresheafSheaf covers G_sing :=
      (isSimplicialPresheafSheaf_iff_of_weakEquivalence covers hG hKanG
        (Functor.whiskerLeft G sSetTopAdj.unit) hwG).1 hSheafG
    let w_sing : F_sing ⟶ G_sing := Functor.whiskerRight w (SSet.toTop ⋙ TopCat.toSSet)
    have hwSing : ∀ W, simplicialGeometricWeakEquivalences (w_sing.app W) := by
      intro W
      have hNat : (Functor.whiskerLeft F sSetTopAdj.unit).app W ≫ w_sing.app W =
          w.app W ≫ (Functor.whiskerLeft G sSetTopAdj.unit).app W :=
        (sSetTopAdj.unit.naturality (w.app W)).symm
      exact simplicialGeometricWeakEquivalences.of_precomp _ _ (hwF W)
        (hNat.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ (hw W) (hwG W))
    exact (isSimplicialPresheafSheaf_iff_of_weakEquivalence covers hKanF hKanG w_sing hwSing).2
      hSheafGsing
  · intro hSheaf
    exact ⟨F_sing, Functor.whiskerLeft F sSetTopAdj.unit, hKanF, hwF, hSheaf⟩

/-- On an objectwise Kan presheaf, `IsHomotopySheaf` coincides with `IsSimplicialPresheafSheaf`. -/
theorem isHomotopySheaf_iff_of_kanValues {B : Type u} [SemilatticeInf B]
    (covers : B → Set B → Prop) (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ W, (F.obj W).KanComplex) :
    IsHomotopySheaf covers F ↔ IsSimplicialPresheafSheaf covers F := by
  rw [isHomotopySheaf_iff_singReal]
  exact (isSimplicialPresheafSheaf_iff_of_weakEquivalence covers hF
    (fun W ↦ singularSet_kanComplex _) (Functor.whiskerLeft F sSetTopAdj.unit)
    (fun W ↦ simplicialGeometricWeakEquivalences_unit (F.obj W))).symm

/-- `IsHomotopySheaf` is invariant under objectwise weak equivalences. -/
theorem isHomotopySheaf_iff_of_weakEquivalence {B : Type u} [SemilatticeInf B]
    (covers : B → Set B → Prop) {F₁ F₂ : Bᵒᵖ ⥤ SSet.{u}}
    (w : F₁ ⟶ F₂) (hw : ∀ W, simplicialGeometricWeakEquivalences (w.app W)) :
    IsHomotopySheaf covers F₁ ↔ IsHomotopySheaf covers F₂ := by
  rw [isHomotopySheaf_iff_singReal, isHomotopySheaf_iff_singReal]
  let w_sing : F₁ ⋙ SSet.toTop ⋙ TopCat.toSSet ⟶ F₂ ⋙ SSet.toTop ⋙ TopCat.toSSet :=
    Functor.whiskerRight w (SSet.toTop ⋙ TopCat.toSSet)
  have hwSing : ∀ W, simplicialGeometricWeakEquivalences (w_sing.app W) := by
    intro W
    have hNat : (Functor.whiskerLeft F₁ sSetTopAdj.unit).app W ≫ w_sing.app W =
        w.app W ≫ (Functor.whiskerLeft F₂ sSetTopAdj.unit).app W :=
      (sSetTopAdj.unit.naturality (w.app W)).symm
    exact simplicialGeometricWeakEquivalences.of_precomp _ _
      (simplicialGeometricWeakEquivalences_unit (F₁.obj W))
      (hNat.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ (hw W)
        (simplicialGeometricWeakEquivalences_unit (F₂.obj W)))
  exact isSimplicialPresheafSheaf_iff_of_weakEquivalence covers
    (fun W ↦ singularSet_kanComplex _) (fun W ↦ singularSet_kanComplex _) w_sing hwSing

/-- `IsHomotopySheaf` is invariant under isomorphism in the projective homotopy category
`(weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).Localization`. -/
theorem isHomotopySheaf_iff_of_localizationIso {B : Type u} [SemilatticeInf B]
    (covers : B → Set B → Prop) {F₁ F₂ : Bᵒᵖ ⥤ SSet.{u}}
    (e : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ
      (MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).obj F₁ ≅
        (MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).obj F₂) :
    IsHomotopySheaf covers F₁ ↔ IsHomotopySheaf covers F₂ := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let L := MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))
  let p₁ := CofibrantObject.HoCat.pResolutionObj F₁
  let Q₁ := CofibrantObject.HoCat.resolutionObj F₁
  let F₂_sing := F₂ ⋙ SSet.toTop ⋙ TopCat.toSSet
  let u₂ : F₂ ⟶ F₂_sing := Functor.whiskerLeft F₂ sSetTopAdj.unit
  have hu₂ : WeakEquivalence u₂ := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W; exact simplicialGeometricWeakEquivalences_unit (F₂.obj W)
  have : IsFibrant F₂_sing := (isProjectivelyFibrant_iff_kanValues F₂_sing).2
    fun W ↦ singularSet_kanComplex _
  have : IsIso (L.map p₁) := localization_isIso p₁
  have : IsIso (L.map u₂) := localization_isIso u₂
  let φ : L.obj Q₁ ⟶ L.obj F₂_sing := L.map p₁ ≫ e.hom ≫ L.map u₂
  have : IsIso φ := inferInstance
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (X := Q₁) (Y := F₂_sing) L φ
  have : IsIso (L.map f) := hf.symm ▸ inferInstance
  have hfW : WeakEquivalence f := (weakEquivalence_iff_localization_isIso f).2 inferInstance
  have hp₁W : ∀ W, simplicialGeometricWeakEquivalences (p₁.app W) :=
    projectiveWeakEquivalence_app p₁ inferInstance
  have hfW' : ∀ W, simplicialGeometricWeakEquivalences (f.app W) :=
    projectiveWeakEquivalence_app f hfW
  have hu₂' : ∀ W, simplicialGeometricWeakEquivalences (u₂.app W) :=
    fun W ↦ simplicialGeometricWeakEquivalences_unit (F₂.obj W)
  calc IsHomotopySheaf covers F₁
      ↔ IsHomotopySheaf covers Q₁ := (isHomotopySheaf_iff_of_weakEquivalence covers p₁ hp₁W).symm
    _ ↔ IsHomotopySheaf covers F₂_sing := isHomotopySheaf_iff_of_weakEquivalence covers f hfW'
    _ ↔ IsHomotopySheaf covers F₂ := (isHomotopySheaf_iff_of_weakEquivalence covers u₂ hu₂').symm

/-- Every homotopy sheaf on a basis containing the empty open `⊥` has a weakly contractible
value on `⊥` (matching the empty covering sieve `∅`). -/
theorem isWeaklyContractible_bot_of_isHomotopySheaf
    {X : TopCat.{u}} {B : Set (Opens X)}
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (F : Bᵒᵖ ⥤ SSet.{u})
    (hSheaf : letI := basisOpensSemilatticeInf hInter
      IsHomotopySheaf (basisOpensCover (B := B)) F) :
    IsWeaklyContractible (F.obj (op ⟨⊥, hBot⟩)) := by
  classical
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let F_sing := F ⋙ SSet.toTop ⋙ TopCat.toSSet
  have hKanF : ∀ W, (F_sing.obj W).KanComplex := fun W ↦ singularSet_kanComplex _
  have hSheafSing : IsSimplicialPresheafSheaf (basisOpensCover (B := B)) F_sing :=
    (isHomotopySheaf_iff_singReal _ F).1 hSheaf
  let sEmpty : PEmpty.{u + 1} → B := PEmpty.elim
  let : LinearOrder PEmpty.{u + 1} := linearOrderOfSTO WellOrderingRel
  have hEmptyS : IsLowerSet (∅ : Set B) := fun _ _ _ h ↦ False.elim h
  have hEmptyU : ∀ V ∈ (∅ : Set B), V ≤ (⟨⊥, hBot⟩ : B) := fun _ h ↦ False.elim h
  have hEmptyCov : basisOpensCover (⟨⊥, hBot⟩ : B) (∅ : Set B) := fun x ↦ False.elim x.2
  have hGen : GeneratesCoveringSieve sEmpty (∅ : Set B) := fun V ↦
    ⟨fun h ↦ False.elim h, fun ⟨i, _⟩ ↦ i.elim⟩
  have hWeq : simplicialGeometricWeakEquivalences
      (coveringNerveRestriction F_sing (fun i : PEmpty.{u + 1} ↦ i.elim : ∀ i, sEmpty i ≤ ⟨⊥, hBot⟩)) :=
    (isLocalAtCoveringSieve_iff_coveringNerveRestriction F_sing hKanF hEmptyS hEmptyU hGen).1
      (hSheafSing ⟨⊥, hBot⟩ ∅ hEmptyS hEmptyU hEmptyCov)
  -- `coveringNerveEval F_sing sEmpty` is isomorphic to `Δ[0]` (terminal simplicial set).
  let eTerm : coveringNerveEval F_sing sEmpty ≅ (Δ[0] : SSet.{u}) := by
    have hInit : IsInitial (coveringNervePresheaf sEmpty) :=
      coveringNervePresheaf_isInitial_of_isEmpty sEmpty
    have hUnique : ∀ n : SimplexCategoryᵒᵖ, Unique ((coveringNerveEval F_sing sEmpty).obj n) := by
      intro n
      have hTensorInit : IsInitial (presheafTensor (coveringNervePresheaf sEmpty) (stdSimplex.obj n.unop)) :=
        IsInitial.ofUniqueHom
          (fun G ↦
            { app W :=
                { app d := ↾fun p ↦ False.elim ((orderedSimplexEquiv d.unop p.1 0).1.elim)
                  naturality _ _ _ := by ext p; exact (orderedSimplexEquiv _ p.1 0).1.elim }
              naturality _ _ _ := by ext d p; exact (orderedSimplexEquiv _ p.1 0).1.elim })
          (fun G f ↦ by ext W d p; exact (orderedSimplexEquiv _ p.1 0).1.elim)
      exact ⟨⟨hTensorInit.to F_sing⟩, fun α ↦ hTensorInit.hom_ext α _⟩
    refine NatIso.ofComponents (fun n ↦
      { hom := ↾fun _ ↦ stdSimplex.objMk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
        inv := ↾fun _ ↦ (hUnique n).default
        hom_inv_id := by ext x; exact (hUnique n).uniq x |>.symm
        inv_hom_id := by
          ext x
          apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm }) ?_
    intro m n f
    ext x
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hWC_eval : IsWeaklyContractible (coveringNerveEval F_sing sEmpty) := by
    have hIsoWeq : simplicialGeometricWeakEquivalences eTerm.hom :=
      isWeakHomotopyEquivalence_of_isIso (toTop.map eTerm.hom)
    rw [isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hIsoWeq]
    exact isWeaklyContractible_stdSimplex ⦋0⦌
  have hWC_sing : IsWeaklyContractible (F_sing.obj (op ⟨⊥, hBot⟩)) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hWeq).2 hWC_eval
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_unit (F.obj (op ⟨⊥, hBot⟩)))).2 hWC_sing

end HomotopySheaves

/-! ### Section 5: HTT Lemma 7.1.4.2 -/

section Lemma7142

/-- **HTT Lemma 7.1.4.2** (general finite-intersection basis of paracompact opens containing `⊥`).
Let `X` be a Hausdorff space and `B` a finite-intersection basis of paracompact open subsets of
`X` containing `⊥`. Whenever `F : Bᵒᵖ ⥤ SSet.{u}` is both projectively cofibrant and a homotopy
sheaf on `B`, the adjunction unit `F ⟶ Sing_X(|F|_X)` is a projective weak equivalence
(objectwise weak homotopy equivalence). -/
theorem isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (F : Bᵒᵖ ⥤ SSet.{u})
    [hCof : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant F]
    (hSheaf : letI := basisOpensSemilatticeInf hInter
      IsHomotopySheaf (basisOpensCover (B := B)) F) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F) := by
  classical
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let : Bot B := ⟨⟨⊥, hBot⟩⟩
  let : OrderBot B := ⟨fun W _ hx ↦ False.elim hx⟩
  have hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B := fun W₁ W₂ ↦ by
    convert hInter {W₁, W₂} using 1
    ext x; simp [RealizedCoveringNerve.mem_intersection]
  have hBotWC : IsWeaklyContractible (F.obj (op (⊥ : B))) :=
    isWeaklyContractible_bot_of_isHomotopySheaf hInter hBot F hSheaf
  obtain ⟨M⟩ := exists_cellularOrderedSimplexModel F hBotWC
  have hCofM' : IsCofibrant M.F' := by
    rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
    unfold trivialFibrations
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
      projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    rw [show initial.to M.F' = initialIsInitial.to M.F' from initial.hom_ext _ _]
    have h := M.projectiveCofibrant initialIsInitial
    simpa only [projectiveCofibrations, projectiveFibrations, diagramWeakEquivalences,
      simplicialKanQuillenModel_fibrations, simplicialKanQuillenModel_weakEquivalences] using h
  -- Cofibrant replacement `pQ : Q ⟶ M.F''` gives weak equivalences `w₁ : Q ⟶ M.F'` and `w₂ : Q ⟶ F`
  -- between projectively cofibrant presheaves.
  let Q := CofibrantObject.HoCat.resolutionObj M.F''
  let pQ : Q ⟶ M.F'' := CofibrantObject.HoCat.pResolutionObj M.F''
  have hWeakToF' : WeakEquivalence M.toF' := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    exact (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF' W)
  have hWeakToF : WeakEquivalence M.toF := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    exact (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF W)
  let w₁ : Q ⟶ M.F' := pQ ≫ M.toF'
  let w₂ : Q ⟶ F := pQ ≫ M.toF
  have hw₁ : WeakEquivalence w₁ := inferInstance
  have hw₂ : WeakEquivalence w₂ := inferInstance
  -- Transfer sheaf property along `F ← M.F'' → M.F'`.
  have hSheafM' : IsSimplicialPresheafSheaf (basisOpensCover (B := B))
      (M.F' ⋙ SSet.toTop ⋙ TopCat.toSSet) := by
    rw [← isHomotopySheaf_iff_singReal]
    have hToF : ∀ W, simplicialGeometricWeakEquivalences (M.toF.app W) :=
      projectiveWeakEquivalence_app M.toF hWeakToF
    have hToF' : ∀ W, simplicialGeometricWeakEquivalences (M.toF'.app W) :=
      projectiveWeakEquivalence_app M.toF' hWeakToF'
    have hSheafM'' : IsHomotopySheaf (basisOpensCover (B := B)) M.F'' :=
      (isHomotopySheaf_iff_of_weakEquivalence _ M.toF hToF).2 hSheaf
    exact (isHomotopySheaf_iff_of_weakEquivalence _ M.toF' hToF').1 hSheafM''
  -- Step 1: Cellular case gives weak equivalence for `(relativeRealizationAdjunction X B).unit.app M.F'`.
  have hUnitM' : WeakEquivalence ((relativeRealizationAdjunction X B).unit.app M.F') := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    rcases W with ⟨W⟩
    have hCell := simplicialGeometricWeakEquivalences_singRealToRelSing_cellular
      hBasis hInter hInter2 hParacompact M.ι M.hasSupport hSheafM' W
    have hFac := whiskerLeft_unit_comp_singRealToRelSing M.ι hInter2
    rw [← hFac]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_unit (M.F'.obj (op W))) hCell
  -- Step 2: Ken Brown's lemma on `relativeRealization_isQuillenAdjunction` along `w₁` and `w₂`.
  have hQAdj := relativeRealization_isQuillenAdjunction X B
  have hRealW₁ : WeakEquivalence ((relativeRealizationFunctor X B).map w₁) :=
    hQAdj.map_cofibrant_weakEquivalence w₁
  have hRealW₂ : WeakEquivalence ((relativeRealizationFunctor X B).map w₂) :=
    hQAdj.map_cofibrant_weakEquivalence w₂
  have hSingRealW₁ : WeakEquivalence
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
        ((relativeRealizationFunctor X B).map w₁)) := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    rw [enrichedUnderlying_relativeSingular_map_app]
    exact ((spacesOverBaseModelCategory_weakEquivalences X B).symm ▸
      (weakEquivalence_iff _).1 hRealW₁) W.unop
  have hSingRealW₂ : WeakEquivalence
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
        ((relativeRealizationFunctor X B).map w₂)) := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    rw [enrichedUnderlying_relativeSingular_map_app]
    exact ((spacesOverBaseModelCategory_weakEquivalences X B).symm ▸
      (weakEquivalence_iff _).1 hRealW₂) W.unop
  -- Step 3: 2-out-of-3 along unit naturality squares for `w₁` and `w₂`.
  have hNat₁ : w₁ ≫ (relativeRealizationAdjunction X B).unit.app M.F' =
      (relativeRealizationAdjunction X B).unit.app Q ≫
        (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
          ((relativeRealizationFunctor X B).map w₁) :=
    (relativeRealizationAdjunction X B).unit.naturality w₁
  have hNat₂ : w₂ ≫ (relativeRealizationAdjunction X B).unit.app F =
      (relativeRealizationAdjunction X B).unit.app Q ≫
        (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
          ((relativeRealizationFunctor X B).map w₂) :=
    (relativeRealizationAdjunction X B).unit.naturality w₂
  have hUnitQ : WeakEquivalence ((relativeRealizationAdjunction X B).unit.app Q) :=
    (weakEquivalence_postcomp_iff ((relativeRealizationAdjunction X B).unit.app Q) _).1
      (by rw [← hNat₁]; infer_instance)
  exact (weakEquivalence_precomp_iff w₂ ((relativeRealizationAdjunction X B).unit.app F)).1
    (by rw [hNat₂]; infer_instance)

/-- **HTT Lemma 7.1.4.2** for the canonical open `F_σ` basis `paracompactOpens X` of a paracompact
Hausdorff space `X`. -/
theorem isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_paracompactOpens
    {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [_hCof : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant F]
    (hSheaf : letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
      IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) F) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    WeakEquivalence ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app F) :=
  isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf
    (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
    empty_mem_paracompactOpenBasis (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2)
    F hSheaf

end Lemma7142

/-! ### Section 6: HTT Theorem 7.1.4.3 -/

section Theorem7143

/-- **HTT Theorem 7.1.4.3 (derived counit weak equivalence).** For any space `Y : Over X`, any
projectively cofibrant presheaf `F : Bᵒᵖ ⥤ SSet.{u}`, and any projective weak equivalence
`w : F ⟶ Sing_X(Y)`, the adjoint morphism `|F|_X ⟶ Y` is a weak equivalence in
`spacesOverBaseModelCategory X B`. -/
theorem isWeakEquivalence_relativeRealization_derivedCounit
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (Y : Over X) (F : Bᵒᵖ ⥤ SSet.{u})
    [_hCof : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant F]
    (w : letI := spacesOverBaseEnrichedOrdinaryCategory X
      letI := simplicialPresheafEnrichedOrdinaryCategory B
      F ⟶ (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj Y)
    [hw : letI := spacesOverBaseEnrichedOrdinaryCategory X
      letI := simplicialPresheafEnrichedOrdinaryCategory B
      letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ
      WeakEquivalence w] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseModelCategory X B
    WeakEquivalence (((relativeRealizationAdjunction X B).homEquiv F Y).symm w) := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let adj := relativeRealizationAdjunction X B
  let f : (relativeRealizationFunctor X B).obj F ⟶ Y := (adj.homEquiv F Y).symm w
  have hTri : adj.unit.app F ≫
      (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map f = w := by
    have := (adj.homEquiv F Y).apply_symm_apply w
    rwa [Adjunction.homEquiv_unit] at this
  have hSheafY : IsSimplicialPresheafSheaf (basisOpensCover (B := B))
      (relativeSingularBasisPresheaf B Y) :=
    isSimplicialPresheafSheaf_relativeSingular hBasis hInter hParacompact Y
  have hSheafF : IsHomotopySheaf (basisOpensCover (B := B)) F := by
    have hSheafSingY : IsHomotopySheaf (basisOpensCover (B := B))
        ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj Y) :=
      (isHomotopySheaf_iff_of_kanValues _ _
        (fun W ↦ relativeSingularSet_kanComplex Y W.unop.1)).2 hSheafY
    have hw' : ∀ W, simplicialGeometricWeakEquivalences (w.app W) :=
      projectiveWeakEquivalence_app w hw
    exact (isHomotopySheaf_iff_of_weakEquivalence _ w hw').2 hSheafSingY
  have hUnit : WeakEquivalence (adj.unit.app F) :=
    isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf
      hBasis hInter hBot hParacompact F hSheafF
  have hSingF : WeakEquivalence
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map f) :=
    (weakEquivalence_precomp_iff (adj.unit.app F) _).1 (by rw [hTri]; exact hw)
  rw [weakEquivalence_iff, spacesOverBaseModelCategory_weakEquivalences]
  intro U
  have hU := projectiveWeakEquivalence_app _ hSingF (op U)
  rwa [enrichedUnderlying_relativeSingular_map_app] at hU

/-- **HTT Theorem 7.1.4.3 (derived counit isomorphism).** The counit of the derived adjunction
`|-|_X^L ⊣ R(Sing_X)` between `Ho(Bᵒᵖ ⥤ SSet)` and `Ho(Over X)` is an isomorphism at every
object of `Ho(Over X)`. -/
theorem isIso_derivedCounit_relativeRealization
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (Z : letI := spacesOverBaseModelCategory X B
      (weakEquivalences (Over X)).Localization) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    IsIso ((relativeRealization_isQuillenAdjunction X B).derivedAdjunction.counit.app Z) := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let hQ := relativeRealization_isQuillenAdjunction X B
  let adj := relativeRealizationAdjunction X B
  let Q_Psh := MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))
  let Q_Over := MorphismProperty.Q (weakEquivalences (Over X))
  let Y : Over X := Q_Over.objPreimage Z
  have : IsFibrant Y := isFibrant_spacesOverBaseModelCategory X B Y
  have hAtY : IsIso (hQ.derivedAdjunction.counit.app (Q_Over.obj Y)) := by
    let g := CofibrantObject.HoCat.pResolutionObj
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj Y)
    let F := CofibrantObject.HoCat.resolutionObj
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj Y)
    let f := (adj.homEquiv F Y).symm g
    have : WeakEquivalence f :=
      isWeakEquivalence_relativeRealization_derivedCounit
        hBasis hInter hBot hParacompact Y F g
    have : IsIso (Q_Psh.map g) := localization_isIso g
    have : IsIso (Q_Over.map f) := localization_isIso f
    let e := hQ.derivedAdjunction.homEquiv (Q_Psh.obj F) (Q_Over.obj Y)
    have hcomp : e (hQ.leftComparison.app F ≫ Q_Over.map f) =
        Q_Psh.map g ≫ hQ.rightComparison.app Y := by
      simpa only [e, f, adj, Equiv.apply_symm_apply] using hQ.derived_homEquiv f
    have he := congrArg e.symm hcomp
    rw [Equiv.symm_apply_apply] at he
    change _ = (hQ.derivedAdjunction.homEquiv _ _).symm _ at he
    rw [Adjunction.homEquiv_counit] at he
    exact (isIso_comp_left_iff
      (hQ.leftDerived.map (Q_Psh.map g ≫ hQ.rightComparison.app Y)) _).1 (by
        rw [← he]; infer_instance)
  exact (NatTrans.isIso_app_iff_of_iso hQ.derivedAdjunction.counit
    (Q_Over.objObjPreimageIso Z)).1 hAtY

/-- **HTT Theorem 7.1.4.3 (full faithfulness of derived `Sing_X`).** The total right derived
functor `R(Sing_X) : Ho(Over X) ⥤ Ho(Bᵒᵖ ⥤ SSet)` is fully faithful. -/
def fullyFaithful_rightDerived_relativeRealization
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    (relativeRealization_isQuillenAdjunction X B).rightDerived.FullyFaithful := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  have : ∀ Z, IsIso ((relativeRealization_isQuillenAdjunction X B).derivedAdjunction.counit.app Z) :=
    fun Z ↦ isIso_derivedCounit_relativeRealization hBasis hInter hBot hParacompact Z
  have : IsIso (relativeRealization_isQuillenAdjunction X B).derivedAdjunction.counit :=
    NatIso.isIso_of_isIso_app _
  exact (relativeRealization_isQuillenAdjunction X B).derivedAdjunction.fullyFaithfulROfIsIsoCounit

/-- **HTT Theorem 7.1.4.3 (essential image characterization).** An object `Q_Psh(F)` of
`Ho(Bᵒᵖ ⥤ SSet)` lies in the essential image of `R(Sing_X) : Ho(Over X) ⥤ Ho(Bᵒᵖ ⥤ SSet)` if and
only if `F` is a homotopy sheaf on `B`. -/
theorem mem_essImage_rightDerived_iff_isHomotopySheaf
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (F : Bᵒᵖ ⥤ SSet.{u}) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    letI := basisOpensSemilatticeInf hInter
    ((relativeRealization_isQuillenAdjunction X B).rightDerived.essImage
      ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).obj F)) ↔
      IsHomotopySheaf (basisOpensCover (B := B)) F := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let hQ := relativeRealization_isQuillenAdjunction X B
  let Q_Psh := MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))
  let Q_Over := MorphismProperty.Q (weakEquivalences (Over X))
  constructor
  · rintro ⟨Z, ⟨eZ⟩⟩
    let Y : Over X := Q_Over.objPreimage Z
    have : IsFibrant Y := isFibrant_spacesOverBaseModelCategory X B Y
    let e : Q_Psh.obj ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj Y) ≅
        Q_Psh.obj F :=
      asIso (hQ.rightComparison.app Y) ≪≫
        hQ.rightDerived.mapIso (Q_Over.objObjPreimageIso Z) ≪≫ eZ
    have hSheafY : IsHomotopySheaf (basisOpensCover (B := B))
        ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj Y) :=
      (isHomotopySheaf_iff_of_kanValues _ _
        (fun W ↦ relativeSingularSet_kanComplex Y W.unop.1)).2
        (isSimplicialPresheafSheaf_relativeSingular hBasis hInter hParacompact Y)
    exact (isHomotopySheaf_iff_of_localizationIso _ e).1 hSheafY
  · intro hSheafF
    let pQ := CofibrantObject.HoCat.pResolutionObj F
    let Q := CofibrantObject.HoCat.resolutionObj F
    have hpQ' : ∀ W, simplicialGeometricWeakEquivalences (pQ.app W) :=
      projectiveWeakEquivalence_app pQ inferInstance
    have hSheafQ : IsHomotopySheaf (basisOpensCover (B := B)) Q :=
      (isHomotopySheaf_iff_of_weakEquivalence _ pQ hpQ').2 hSheafF
    have hUnitQ : WeakEquivalence ((relativeRealizationAdjunction X B).unit.app Q) :=
      isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf
        hBasis hInter hBot hParacompact Q hSheafQ
    let Y : Over X := (relativeRealizationFunctor X B).obj Q
    have : IsFibrant Y := isFibrant_spacesOverBaseModelCategory X B Y
    have : IsIso (Q_Psh.map pQ) := localization_isIso pQ
    have : IsIso (Q_Psh.map ((relativeRealizationAdjunction X B).unit.app Q)) :=
      localization_isIso _
    exact ⟨Q_Over.obj Y, ⟨(asIso (hQ.rightComparison.app Y)).symm ≪≫
      (asIso (Q_Psh.map ((relativeRealizationAdjunction X B).unit.app Q))).symm ≪≫
      asIso (Q_Psh.map pQ)⟩⟩

/-- **HTT Theorem 7.1.4.3** (general finite-intersection basis of paracompact opens containing `⊥`).
For every projectively cofibrant simplicial presheaf `F : Bᵒᵖ ⥤ SSet.{u}`, the unit map
`F ⟶ Sing_X(|F|_X)` exhibits `Sing_X(|F|_X)` as a **sheafification** (universal localization into
the full subcategory of homotopy sheaves in `Ho(Bᵒᵖ ⥤ SSet)`) of `F`:
1. `Sing_X(|F|_X)` is a sheaf on `B` (`IsSimplicialPresheafSheaf`), and
2. for every homotopy sheaf `G : Bᵒᵖ ⥤ SSet.{u}` on `B`, precomposition with the homotopy-category
   image of the unit `F ⟶ Sing_X(|F|_X)` is a bijection on Hom-sets in `Ho(Bᵒᵖ ⥤ SSet)`. -/
theorem relativeRealization_unit_sheafification
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (F : Bᵒᵖ ⥤ SSet.{u})
    [_hCof : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant F] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := basisOpensSemilatticeInf hInter
    IsSimplicialPresheafSheaf (basisOpensCover (B := B))
        (relativeSingularBasisPresheaf B (RelativeRealization.obj F)) ∧
    ∀ (G : Bᵒᵖ ⥤ SSet.{u}),
      IsHomotopySheaf (basisOpensCover (B := B)) G →
      Function.Bijective
        (fun φ :
            (MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).obj
              ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
                ((relativeRealizationFunctor X B).obj F)) ⟶
            (MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).obj G ↦
          (MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map
              ((relativeRealizationAdjunction X B).unit.app F) ≫ φ) := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  refine ⟨isSimplicialPresheafSheaf_relativeSingular hBasis hInter hParacompact
      (RelativeRealization.obj F), fun G hSheafG ↦ ?_⟩
  let hQ := relativeRealization_isQuillenAdjunction X B
  let adj := relativeRealizationAdjunction X B
  let Q_Psh := MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))
  let Q_Over := MorphismProperty.Q (weakEquivalences (Over X))
  have : IsFibrant ((relativeRealizationFunctor X B).obj F) :=
    isFibrant_spacesOverBaseModelCategory X B _
  -- Identify `Q_Psh.map (adj.unit.app F)` with `hQ.derivedAdjunction.unit.app (Q_Psh.obj F)` up to iso.
  have hUnitEq :
      hQ.derivedAdjunction.unit.app (Q_Psh.obj F) ≫ hQ.rightDerived.map (hQ.leftComparison.app F) =
        Q_Psh.map (adj.unit.app F) ≫ hQ.rightComparison.app ((relativeRealizationFunctor X B).obj F) := by
    have h := hQ.derived_homEquiv (𝟙 ((relativeRealizationFunctor X B).obj F))
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at h
    have h1 : hQ.leftComparison.app F ≫ (MorphismProperty.Q (weakEquivalences (Over X))).map
        (𝟙 ((relativeRealizationFunctor X B).obj F)) = hQ.leftComparison.app F := by
      rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _
    have h2 : (relativeRealizationAdjunction X B).unit.app F ≫
        (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
          (𝟙 ((relativeRealizationFunctor X B).obj F)) =
        (relativeRealizationAdjunction X B).unit.app F := by
      rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _
    rw [h1, h2] at h
    exact h
  -- Express `Q_Psh.obj G` in the essential image of `hQ.rightDerived`.
  obtain ⟨Z, ⟨eZ⟩⟩ := (mem_essImage_rightDerived_iff_isHomotopySheaf
    hBasis hInter hBot hParacompact G).2 hSheafG
  let hFF := fullyFaithful_rightDerived_relativeRealization hBasis hInter hBot hParacompact
  let ηIso : Q_Psh.obj ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
        ((relativeRealizationFunctor X B).obj F)) ≅
      hQ.rightDerived.obj (hQ.leftDerived.obj (Q_Psh.obj F)) :=
    asIso (hQ.rightComparison.app ((relativeRealizationFunctor X B).obj F)) ≪≫
      (hQ.rightDerived.mapIso (asIso (hQ.leftComparison.app F))).symm
  have hUnitFac : Q_Psh.map (adj.unit.app F) =
      hQ.derivedAdjunction.unit.app (Q_Psh.obj F) ≫ ηIso.inv := by
    dsimp only [ηIso]
    rw [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, asIso_hom, ← Category.assoc, hUnitEq,
      Category.assoc, asIso_inv, IsIso.hom_inv_id, Category.comp_id]
  -- Precomposition with `hQ.derivedAdjunction.unit.app (Q_Psh.obj F)` into `hQ.rightDerived.obj Z`
  -- is a bijection because `hQ.rightDerived` is fully faithful.
  have hBijDerived : Function.Bijective
      (fun ψ : hQ.rightDerived.obj (hQ.leftDerived.obj (Q_Psh.obj F)) ⟶ hQ.rightDerived.obj Z ↦
        hQ.derivedAdjunction.unit.app (Q_Psh.obj F) ≫ ψ) := by
    have hEq : (fun ψ : hQ.rightDerived.obj (hQ.leftDerived.obj (Q_Psh.obj F)) ⟶
          hQ.rightDerived.obj Z ↦ hQ.derivedAdjunction.unit.app (Q_Psh.obj F) ≫ ψ) =
        (hQ.derivedAdjunction.homEquiv (Q_Psh.obj F) Z) ∘ hFF.preimage := by
      funext ψ
      rw [Function.comp_apply, Adjunction.homEquiv_unit, hFF.map_preimage]
    rw [hEq]
    exact (hQ.derivedAdjunction.homEquiv (Q_Psh.obj F) Z).bijective.comp hFF.homEquiv.symm.bijective
  -- Transport `hBijDerived` along the isomorphisms `ηIso` and `eZ`.
  let transport :
      (Q_Psh.obj ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
          ((relativeRealizationFunctor X B).obj F)) ⟶ Q_Psh.obj G) ≃
      (hQ.rightDerived.obj (hQ.leftDerived.obj (Q_Psh.obj F)) ⟶ hQ.rightDerived.obj Z) :=
    { toFun := fun φ ↦ ηIso.inv ≫ φ ≫ eZ.inv
      invFun := fun ψ ↦ ηIso.hom ≫ ψ ≫ eZ.hom
      left_inv := fun φ ↦ by simp [Category.assoc]
      right_inv := fun ψ ↦ by simp [Category.assoc] }
  let postE : (Q_Psh.obj F ⟶ hQ.rightDerived.obj Z) ≃ (Q_Psh.obj F ⟶ Q_Psh.obj G) :=
    { toFun := fun α ↦ α ≫ eZ.hom
      invFun := fun β ↦ β ≫ eZ.inv
      left_inv := fun α ↦ by simp [Category.assoc]
      right_inv := fun β ↦ by simp [Category.assoc] }
  have hFactor :
      (fun φ :
          Q_Psh.obj ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
            ((relativeRealizationFunctor X B).obj F)) ⟶ Q_Psh.obj G ↦
        Q_Psh.map (adj.unit.app F) ≫ φ) =
      postE ∘ (fun ψ ↦ hQ.derivedAdjunction.unit.app (Q_Psh.obj F) ≫ ψ) ∘ transport := by
    funext φ
    simp only [Function.comp_apply, postE, transport, Equiv.coe_fn_mk, hUnitFac, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [hFactor]
  exact postE.bijective.comp (hBijDerived.comp transport.bijective)

/-- **HTT Theorem 7.1.4.3** for the canonical open `F_σ` basis `paracompactOpens X` of a paracompact
Hausdorff space `X`. For every projectively cofibrant `F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}`, the
unit map `F ⟶ Sing_X(|F|_X)` exhibits `Sing_X(|F|_X)` as a sheafification of `F`. -/
theorem relativeRealization_unit_sheafification_paracompactOpens
    {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [_hCof : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant F] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
    IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X))
        (relativeSingularBasisPresheaf (paracompactOpens X) (RelativeRealization.obj F)) ∧
    ∀ (G : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}),
      IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) G →
      Function.Bijective
        (fun φ :
            (MorphismProperty.Q (weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))).obj
              ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X
                (paracompactOpens X))).obj
                ((relativeRealizationFunctor X (paracompactOpens X)).obj F)) ⟶
            (MorphismProperty.Q (weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))).obj G ↦
          (MorphismProperty.Q (weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))).map
              ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app F) ≫ φ) :=
  relativeRealization_unit_sheafification
    (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
    empty_mem_paracompactOpenBasis (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2) F

end Theorem7143

end

end HigherToposTheory.RelativeSingularSheafification
