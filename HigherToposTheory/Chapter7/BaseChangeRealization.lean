module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter7.ClosedSubspaceSectionExtension
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
public import HigherToposTheory.Chapter7.SimplicialPresheafCellularModel
public import HigherToposTheory.Chapter7.SpacesOverBaseModel
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

import HigherToposTheory.Chapter1.DiagramQuillenRestriction
import HigherToposTheory.Chapter1.GeometricKanLifting
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.RealizedKanComparison
import all HigherToposTheory.Chapter1.RealizedStandardProducts
import HigherToposTheory.Chapter1.RealizedOpenCells
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RealizedCoveringNerve
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import HigherToposTheory.Chapter7.RelativeSingularToposEquivalence
import all HigherToposTheory.Chapter7.SpacesOverBaseModel
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import Mathlib.AlgebraicTopology.ModelCategory.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.Topology.PartitionOfUnity

/-!
# Base Change for Relative Geometric Realization on Paracompact Spaces (HTT §7.1.5)

Formalization of **HTT Proposition 7.1.5.1** together with the corrected straight-line-homotopy
Kan subcomplex criterion of **HTT Remark 7.1.5.3** and a formal disproof of the Kan-complex
claim in **HTT Lemma 7.1.5.2** (April 9, 2017,
[PDF pp. 722–725](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=722),
printed pp. 704–707; see Hub erratum `#3548` and work unit `#3547`).

## Main Results

1. **Kan cylinder lifting criterion**: `simplicialGeometricWeakEquivalences_of_cylinder_lifting`.
2. **Cellular ordered-simplex presheaves and locally-finite straight-line homotopies**:
   `cellularPresheafOfSupport`, `locallyFiniteSliceMappingSpace`, and continuous straight-line
   homotopy construction on arbitrary topological spaces (without local compactness).
3. **HTT Lemma 7.1.5.2 erratum (`Hub #3548`)**:
   `not_kanComplex_locallyFiniteSliceMappingSpace` formally disproves the assertion that the
   locally-finite-support subcomplex `Map^0_{Top/Y}(X, |F|_Y)` is a Kan complex, via the
   3-vertex counterexample `X = Y = *`, `V = Fin 3`, `F(*) = Λ[2, 1]`.
4. **HTT Remark 7.1.5.3 (corrected working replacement for Lemma 7.1.5.2)**:
   `simplicialGeometricWeakEquivalences_of_straightLineClosed` proves that for any Kan
   subcomplex `M¹ ⊆ Map_{Top/Y}(X, |F|_Y)` containing `Map^0` and closed under the piecewise-linear
   straight-line homotopies of Remark 7.1.5.3, the inclusion `M¹ ↪ Map_{Top/Y}(X, |F|_Y)` is a
   weak homotopy equivalence of Kan complexes.
5. **HTT Proposition 7.1.5.1**:
   `isWeakEquivalence_baseChangeComparison` proves that for any continuous map
   `p : X ⟶ Y` between paracompact Hausdorff spaces and any projectively cofibrant simplicial
   presheaf `F : (paracompactOpens Y)ᵒᵖ ⥤ SSet`, the lax-commutativity comparison morphism
   `η_F : |q^* F|_X ⟶ |F|_Y ×_Y X` is a weak equivalence in
   `spacesOverBaseModelCategory X (paracompactOpens X)`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty Opposite SSet
open TopologicalSpace Convexity HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

set_option autoImplicit false

namespace HigherToposTheory.BaseChangeRealization

noncomputable section

/-! ### Section 1: Kan Cylinder Lifting Criterion -/

section KanCylinderLifting

open CartesianMonoidalCategory

private def tensorHornOneIso (X : SSet.{u}) (i : Fin 2) :
    X ⊗ (Λ[1, i] : SSet.{u}) ≅ X where
  hom := fst X (Λ[1, i] : SSet.{u})
  inv :=
    { app d := ↾fun x ↦ (x, ⟨stdSimplex.const 1 i d, by
        rcases d with ⟨⟨m⟩⟩
        rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
        have hrev : i.rev ≠ i := by fin_cases i <;> decide
        refine ⟨⟨i.rev, hrev⟩, ?_⟩
        rw [stdSimplex.mem_face_iff]
        intro j
        rw [Finset.mem_compl, Finset.mem_singleton]
        exact hrev.symm⟩)
      naturality {d e} f := by
        apply ConcreteCategory.hom_ext; intro x
        apply Prod.ext
        · rfl
        · apply Subtype.ext; apply stdSimplex.ext; intro j; rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext d; rcases d with ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext; rintro ⟨x, ⟨y, hy⟩⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext; apply stdSimplex.ext; intro j
      rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hy
      obtain ⟨⟨k, hk⟩, hface⟩ := hy
      have hk' : k ≠ i := hk
      rw [stdSimplex.mem_face_iff] at hface
      have hne : y j ≠ k := by
        have hmem := hface j
        rwa [Finset.mem_compl, Finset.mem_singleton] at hmem
      have hjlt := (y j).isLt
      fin_cases i <;> fin_cases k
      · exact absurd rfl hk'
      · change (0 : Fin 2) = y j
        have : (y j).val ≠ 1 := fun h ↦ hne (Fin.ext h)
        exact Fin.ext (by omega)
      · change (1 : Fin 2) = y j
        have : (y j).val ≠ 0 := fun h ↦ hne (Fin.ext h)
        exact Fin.ext (by omega)
      · exact absurd rfl hk'
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem tensorHornOneIso_inv_comp_whiskerLeft (X : SSet.{u}) (i : Fin 2) :
    (tensorHornOneIso X i).inv ≫ (X ◁ Λ[1, i].ι) =
      if i = 0 then SSet.ι₀ else SSet.ι₁ := by
  fin_cases i
  · change (tensorHornOneIso X 0).inv ≫ (X ◁ Λ[1, 0].ι) = SSet.ι₀
    apply NatTrans.ext; funext d; rcases d with ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext; intro x
    apply Prod.ext
    · rfl
    · apply stdSimplex.ext; intro j
      exact (SSet.ι₀_app_snd_apply x j).symm
  · change (tensorHornOneIso X 1).inv ≫ (X ◁ Λ[1, 1].ι) = SSet.ι₁
    apply NatTrans.ext; funext d; rcases d with ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext; intro x
    apply Prod.ext
    · rfl
    · apply stdSimplex.ext; intro j
      exact (SSet.ι₁_app_snd_apply x j).symm

private theorem ι₀_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₀ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₀ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem ι₁_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₁ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₁ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl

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
      ← Subcomplex.unionProd.ι₁_ι_assoc S Λ[1, i], fill.fac_left, hTop1, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  · rw [← Subcomplex.unionProd.ι₂_ι_assoc S Λ[1, i], fill.fac_left, hTop2]

/-- **Kan cylinder lifting criterion.** A morphism `p : A ⟶ B` between Kan complexes is a weak
homotopy equivalence if every boundary-lifting problem `(f : ∂Δ[n] ⟶ A, g : Δ[n] ⟶ B)` admits a
cylinder homotopy `(H_top, H_side, G)` in `(A, B)` moving `(f, g)` into `A`. -/
theorem simplicialGeometricWeakEquivalences_of_cylinder_lifting
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (p : A ⟶ B)
    (h : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ A) (g : (Δ[n] : SSet.{u}) ⟶ B),
      f ≫ p = ∂Δ[n].ι ≫ g →
      ∃ (H_top : (Δ[n] : SSet.{u}) ⟶ A)
        (H_side : (∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A)
        (G : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B),
        SSet.ι₀ ≫ H_side = f ∧
        SSet.ι₁ ≫ H_side = ∂Δ[n].ι ≫ H_top ∧
        SSet.ι₀ ≫ G = g ∧
        SSet.ι₁ ≫ G = H_top ≫ p ∧
        (∂Δ[n].ι ▷ (Δ[1] : SSet.{u})) ≫ G = H_side ≫ p) :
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
  obtain ⟨r, hr, K_def, hK₀, hK₁, _⟩ :=
    exists_relativeDeformationRetraction_of_anodyne i hi
  -- Extend `(g, (f_E ▷ Δ[1]) ≫ K_def ≫ q)` along `B ⟶ ⊤` (since `B` is Kan) to get `G₀ : Δ[n] ⊗ Δ[1] ⟶ B`.
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have : Fibration (terminal.from B) := (isFibrant_iff B).1 (inferInstance : IsFibrant B)
  obtain ⟨G₀, _, hG₀_1, hG₀_side⟩ := exists_cylinder_lift_of_fibration (terminal.from B) ∂Δ[n] 1
    g ((f_E ▷ (Δ[1] : SSet.{u})) ≫ K_def ≫ q) (terminal.from _)
    (by
      simp only [h10, ↓reduceIte]
      rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, ← Category.assoc SSet.ι₁,
        hK₁, Category.id_comp, sq.w])
    (terminalIsTerminal.hom_ext _ _)
    (terminalIsTerminal.hom_ext _ _)
  simp only [h10, ↓reduceIte] at hG₀_1
  let g₀ : (Δ[n] : SSet.{u}) ⟶ B := SSet.ι₀ ≫ G₀
  let f : (∂Δ[n] : SSet.{u}) ⟶ A := f_E ≫ r
  have hfg : f ≫ p = ∂Δ[n].ι ≫ g₀ := by
    dsimp only [f, g₀]
    calc (f_E ≫ r) ≫ p
        = f_E ≫ (r ≫ i) ≫ q := by rw [← hfac, Category.assoc, Category.assoc]
      _ = f_E ≫ (SSet.ι₀ ≫ K_def) ≫ q := by rw [hK₀]
      _ = SSet.ι₀ ≫ (f_E ▷ (Δ[1] : SSet.{u})) ≫ K_def ≫ q := by
          rw [← Category.assoc SSet.ι₀, ι₀_whiskerRight, Category.assoc, Category.assoc]
      _ = SSet.ι₀ ≫ (∂Δ[n].ι ▷ (Δ[1] : SSet.{u})) ≫ G₀ := by rw [hG₀_side]
      _ = ∂Δ[n].ι ≫ SSet.ι₀ ≫ G₀ := by rw [← Category.assoc, ι₀_whiskerRight, Category.assoc]
  obtain ⟨H_top, H_side, G, hH₀, hH₁, hG₀, hG₁, hSG⟩ := h n f g₀ hfg
  -- Step 1: Lift `(H_top ≫ i, H_side ≫ i, G)` along `q` from the `1`-end.
  obtain ⟨K₁, hK₁_q, hK₁_1, hK₁_side⟩ := exists_cylinder_lift_of_fibration q ∂Δ[n] 1
    (H_top ≫ i) (H_side ≫ i) G
    (by simp only [h10, ↓reduceIte]; rw [← Category.assoc, hH₁, Category.assoc])
    (by simp only [h10, ↓reduceIte]; rw [Category.assoc, hfac, hG₁])
    (by rw [Category.assoc, hfac, hSG])
  let g₁ : (Δ[n] : SSet.{u}) ⟶ E := SSet.ι₀ ≫ K₁
  have hg₁_q : g₁ ≫ q = g₀ := by rw [Category.assoc, hK₁_q, hG₀]
  have hg₁_bdry : ∂Δ[n].ι ≫ g₁ = f_E ≫ r ≫ i := by
    dsimp only [g₁]
    rw [← Category.assoc, ← ι₀_whiskerRight, Category.assoc, hK₁_side, ← Category.assoc,
      hH₀, Category.assoc]
  -- Step 2: Undo the deformation retraction along `K_def` over `G₀` starting from `t = 0`.
  obtain ⟨K₂, hK₂_q, hK₂_0, hK₂_side⟩ := exists_cylinder_lift_of_fibration q ∂Δ[n] 0
    g₁ ((f_E ▷ (Δ[1] : SSet.{u})) ≫ K_def) G₀
    (by
      simp only [↓reduceIte]
      rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, hK₀, ← hg₁_bdry])
    (by simp only [↓reduceIte]; exact hg₁_q.symm)
    (by rw [Category.assoc, hG₀_side])
  refine ⟨⟨SSet.ι₁ ≫ K₂, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← ι₁_whiskerRight, Category.assoc, hK₂_side, ← Category.assoc,
      ι₁_whiskerRight, Category.assoc, hK₁, Category.comp_id]
  · rw [Category.assoc, hK₂_q, hG₀_1]

end KanCylinderLifting

/-! ### Section 2: Open `F_σ` Basis and Cellular Ordered-Simplex Presheaves -/

section CellularGeometry

open scoped unitInterval

/-- The vertex set of a simplex of `orderedSimplex V`. -/
@[expose] def orderedSimplexVertices {V : Type u} [LinearOrder V] {m : SimplexCategory}
    (x : (orderedSimplex V).obj (op m)) : Finset V :=
  Finset.univ.image (orderedSimplexEquiv m x)

/-- **HTT Lemma 7.1.5.2 presheaf construction.** Given a collection of open subsets `B` of `Y`,
a linearly ordered set `V`, and an antitone support assignment `U : Finset V → B` (with
`U ∅ = ⊤`), `cellularPresheafOfSupport U` assigns to `W : B` the subcomplex of `orderedSimplex V`
spanned by simplices `x` with `W ≤ U (orderedSimplexVertices x)`. -/
@[expose] def cellularPresheafOfSupport {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V] (U : Finset V → B)
    (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀) : Bᵒᵖ ⥤ SSet.{u} where
  obj W :=
    { obj m := { x : (orderedSimplex V).obj m // W.unop ≤ U (orderedSimplexVertices x) }
      map {m₁ m₂} θ := ↾fun x ↦
        ⟨(orderedSimplex V).map θ x.1, x.2.trans (hAnti (by
          intro v hv
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (θ.unop.toOrderHom j))))⟩
      map_id _ := by ext x; rfl
      map_comp _ _ := by ext x; rfl }
  map {W₂ W₁} k :=
    { app m := ↾fun x ↦ ⟨x.1, (leOfHom k.unop).trans x.2⟩
      naturality _ _ _ := by ext x; rfl }
  map_id _ := by ext m x; rfl
  map_comp _ _ := by ext m x; rfl

/-- The canonical monomorphism `cellularPresheafOfSupport U ⟶ const (orderedSimplex V)`. -/
@[expose] def cellularPresheafOfSupport_ι {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V] (U : Finset V → B)
    (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀) :
    cellularPresheafOfSupport U hAnti ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V) where
  app _ :=
    { app _ := ↾fun x ↦ x.1
      naturality _ _ _ := by ext x; rfl }
  naturality _ _ _ := by ext m x; rfl

theorem mono_cellularPresheafOfSupport_ι {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V] (U : Finset V → B)
    (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀) :
    Mono (cellularPresheafOfSupport_ι U hAnti) := by
  have hApp : ∀ W : Bᵒᵖ, Mono ((cellularPresheafOfSupport_ι U hAnti).app W) := fun W ↦ by
    have hDeg : ∀ m : SimplexCategoryᵒᵖ,
        Mono (((cellularPresheafOfSupport_ι U hAnti).app W).app m) := fun m ↦
      (mono_iff_injective _).2 (fun _ _ h ↦ Subtype.ext h)
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

theorem cellularPresheafOfSupport_hasSupport {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V] (U : Finset V → B)
    (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (V₀ : Finset V) (hV₀ : V₀.Nonempty) (W : B) :
    W ≤ U V₀ ↔
      orderedSubSimplex V₀ ≤ Subcomplex.range ((cellularPresheafOfSupport_ι U hAnti).app (op W)) := by
  constructor
  · intro hW m x hx
    have hSub : orderedSimplexVertices x ⊆ V₀ := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
      exact hx j
    exact ⟨⟨x, hW.trans (hAnti hSub)⟩, rfl⟩
  · intro hSub
    have hcard : V₀.card = (V₀.card - 1) + 1 := by have := Finset.card_pos.2 hV₀; omega
    let e := V₀.orderIsoOfFin hcard
    let x : (orderedSimplex V) _⦋V₀.card - 1⦌ :=
      (orderedSimplexEquiv ⦋V₀.card - 1⦌).symm ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.monotone h⟩
    have hxMem : x ∈ (orderedSubSimplex V₀).obj (op ⦋V₀.card - 1⦌) := fun i ↦ by
      change (e i).1 ∈ V₀; exact (e i).2
    obtain ⟨y, hy⟩ := hSub (op ⦋V₀.card - 1⦌) hxMem
    have hVerts : orderedSimplexVertices y.1 = V₀ := by
      rw [show y.1 = x from hy]
      ext v
      simp only [orderedSimplexVertices, Finset.mem_image, Finset.mem_univ, true_and, x,
        Equiv.apply_symm_apply]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hv; exact ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
    have hyW := y.2
    rwa [hVerts] at hyW

private theorem isQuotientMap_prod_left {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] [LocallyCompactSpace γ]
    {f : α → β} (hf : Topology.IsQuotientMap f) :
    Topology.IsQuotientMap (fun p : α × γ ↦ (f p.1, p.2)) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun U ↦ ?_⟩,
    fun ⟨b, c⟩ ↦ let ⟨a, ha⟩ := hf.surjective b; ⟨(a, c), Prod.ext ha rfl⟩⟩
  constructor
  · intro hU; exact hU.preimage (hf.continuous.prodMap continuous_id)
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
  · intro hU; exact hU.preimage ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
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

variable {Y : TopCat.{u}} {B : Set (Opens Y)} {V : Type u} [LinearOrder V]
variable {F : Bᵒᵖ ⥤ SSet.{u}} (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V))

/-- Vertices of an `n`-simplex of `F(W)` via `ι : F ⟶ const (orderedSimplex V)`. -/
@[expose] def cellVertices {W : B} {n : SimplexCategory} (a : (F.obj (op W)).obj (op n)) :
    Fin (n.len + 1) → V :=
  orderedSimplexEquiv n ((ι.app (op W)).app (op n) a)

private theorem cellVertices_restrict {W₁ W₂ : B} (k : W₁ ⟶ W₂) {n : SimplexCategory}
    (a : (F.obj (op W₂)).obj (op n)) :
    cellVertices ι ((F.map k.op).app (op n) a) = cellVertices ι a := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (ι.naturality k.op) (op n)) a
  exact congrArg (fun z ↦ ⇑(orderedSimplexEquiv n z)) h

private theorem cellVertices_map {W : B} {m l : SimplexCategory} (k : m ⟶ l)
    (a : (F.obj (op W)).obj (op l)) :
    cellVertices ι ((F.obj (op W)).map k.op a) = cellVertices ι a ∘ k.toOrderHom := by
  have h := ((ι.app (op W)).naturality_apply k.op a)
  funext j
  change orderedSimplexEquiv m ((ι.app (op W)).app (op m) ((F.obj (op W)).map k.op a)) j = _
  rw [h]
  rfl

/-- Barycentric weight coordinates on `RelativeRealization.Space F` induced by
`ι : F ⟶ const (orderedSimplex V)`. -/
@[expose] def relWeights (z : RelativeRealization.Space F) : StdSimplex ℝ V :=
  Quot.lift (fun c : RelativeRealization.Cells F ↦ c.2.2.map (cellVertices ι c.1.2.2)) (by
    rintro _ _ (⟨k, m, a, x, s⟩ | ⟨W, k, a, x, s⟩)
    · exact congrArg (fun f ↦ s.map f) (cellVertices_restrict ι k a)
    · dsimp only [RelativeRealization.cell]
      rw [cellVertices_map ι k a, StdSimplex.map_map]; rfl) z

@[simp] theorem relWeights_ι (W : B) (n : SimplexCategory)
    (a : (F.obj (op W)).obj (op n)) (x : W.1) (s : StdSimplex ℝ (Fin (n.len + 1))) :
    relWeights ι (RelativeRealization.ι F W n a (x, s)) = s.map (cellVertices ι a) := by
  rfl

theorem continuous_relWeight (v : V) :
    Continuous (fun z : RelativeRealization.Space F ↦ (relWeights ι z).weights v) := by
  classical
  rw [isQuotientMap_quot_mk.continuous_iff]
  apply continuous_sigma
  intro i
  change Continuous (fun p : i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1)) ↦
    (p.2.map (cellVertices ι i.2.2)).weights v)
  have hEq : (fun p : i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1)) ↦
      (p.2.map (cellVertices ι i.2.2)).weights v) =
      fun p ↦ ∑ j : Fin (i.2.1.len + 1), if cellVertices ι i.2.2 j = v then p.2.weights j else 0 := by
    funext ⟨x, s⟩
    rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
  rw [hEq]
  let term (j : Fin (i.2.1.len + 1)) (p : i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) : ℝ :=
    if cellVertices ι i.2.2 j = v then p.2.weights j else 0
  have hterm : ∀ j, Continuous (term j) := fun j ↦ by
    by_cases h : cellVertices ι i.2.2 j = v
    · simp only [term, h, ↓reduceIte]
      exact (StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd
    · simp only [term, h, ↓reduceIte]; exact continuous_const
  refine Finset.induction_on (Finset.univ : Finset (Fin (i.2.1.len + 1)))
    (by simpa using (continuous_const : Continuous (fun _ : i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1)) ↦ (0 : ℝ))))
    (fun a sFin ha hsFin ↦ ?_)
  exact ((hterm a).add hsFin).congr fun p ↦ (Finset.sum_insert (f := fun j ↦ term j p) ha).symm

private theorem relWeights_support_subset_range {W : B} {n : SimplexCategory}
    (a : (F.obj (op W)).obj (op n)) (s : StdSimplex ℝ (Fin (n.len + 1)))
    (v : V) (hv : (s.map (cellVertices ι a)).weights v ≠ 0) :
    v ∈ Set.range (cellVertices ι a) := by
  by_contra h
  exact hv (Finsupp.mapDomain_of_notMem_range _ _ h)

/-- In `RelativeRealization.Space F` for a sub-constant presheaf over a binary-intersection-closed
basis, points are uniquely determined by their base point in `Y` and their barycentric weights. -/
theorem relSpace_ext [Mono ι] (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    {z₁ z₂ : RelativeRealization.Space F}
    (hb : RelativeRealization.base F z₁ = RelativeRealization.base F z₂)
    (hw : relWeights ι z₁ = relWeights ι z₂) : z₁ = z₂ := by
  classical
  have reduce : ∀ (S : Finset V) (W : B) (n : SimplexCategory)
      (a : (F.obj (op W)).obj (op n)) (x : W.1) (s : StdSimplex ℝ (Fin (n.len + 1))),
      S = (s.map (cellVertices ι a)).weights.support →
      ∃ (m : ℕ) (hcard : S.card = m + 1) (a' : (F.obj (op W)).obj (op ⦋m⦌))
        (s' : StdSimplex ℝ (Fin (m + 1))),
        RelativeRealization.ι F W n a (x, s) = RelativeRealization.ι F W ⦋m⦌ a' (x, s') ∧
        cellVertices ι a' = (fun i ↦ (S.orderIsoOfFin hcard i).1) ∧
        (∀ i, s'.weights i = (s.map (cellVertices ι a)).weights (S.orderIsoOfFin hcard i).1) := by
    intro S W n a x s hS
    have hSne : S.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have htot := (s.map (cellVertices ι a)).total
      rw [Finsupp.sum, ← hS, hE, Finset.sum_empty] at htot
      exact zero_ne_one htot
    let m : ℕ := S.card - 1
    have hcard : S.card = m + 1 := by have := Finset.card_pos.2 hSne; omega
    let eS := S.orderIsoOfFin hcard
    have hMemRange : ∀ i : Fin (m + 1), (eS i).1 ∈ Set.range (cellVertices ι a) := fun i ↦
      relWeights_support_subset_range ι a s (eS i).1
        (Finsupp.mem_support_iff.1 (hS ▸ (eS i).2))
    let pre (i : Fin (m + 1)) : Finset (Fin (n.len + 1)) :=
      Finset.univ.filter (fun j ↦ cellVertices ι a j = (eS i).1)
    have hPreNe : ∀ i, (pre i).Nonempty := fun i ↦ by
      obtain ⟨j, hj⟩ := hMemRange i
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    let σFun : Fin (m + 1) → Fin (n.len + 1) := fun i ↦ (pre i).min' (hPreNe i)
    have hσSpec : ∀ i, cellVertices ι a (σFun i) = (eS i).1 := fun i ↦
      (Finset.mem_filter.1 (Finset.min'_mem (pre i) (hPreNe i))).2
    have hσMono : Monotone σFun := by
      intro i₁ i₂ hi
      by_contra hlt; push Not at hlt
      have hMonoA : Monotone (cellVertices ι a) :=
        (orderedSimplexEquiv n ((ι.app (op W)).app (op n) a)).monotone
      have hle : (eS i₂).1 ≤ (eS i₁).1 := by
        rw [← hσSpec i₂, ← hσSpec i₁]; exact hMonoA hlt.le
      have hEq : i₁ = i₂ := le_antisymm hi (eS.le_iff_le.1 hle)
      subst hEq; exact lt_irrefl _ hlt
    let σ_op : ⦋m⦌ ⟶ n := SimplexCategory.Hom.mk ⟨σFun, hσMono⟩
    let a' : (F.obj (op W)).obj (op ⦋m⦌) := (F.obj (op W)).map σ_op.op a
    have ha'Verts : cellVertices ι a' = fun i ↦ (eS i).1 := by
      funext i; rw [cellVertices_map]; exact hσSpec i
    let s' : StdSimplex ℝ (Fin (m + 1)) :=
      ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (s.map (cellVertices ι a)).weights (eS i).1),
        fun i ↦ (s.map (cellVertices ι a)).nonneg _,
        by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          change ∑ i : Fin (m + 1), (s.map (cellVertices ι a)).weights (eS i).1 = 1
          have htot := (s.map (cellVertices ι a)).total
          rw [Finsupp.sum, ← hS] at htot
          rw [← htot]
          refine Finset.sum_bij (fun i _ ↦ (eS i).1) (fun i _ ↦ (eS i).2)
            (fun _ _ _ _ h ↦ eS.injective (Subtype.ext h))
            (fun v hv ↦ ⟨eS.symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val (eS.apply_symm_apply ⟨v, hv⟩)⟩)
            (fun _ _ ↦ rfl)⟩
    -- Collapse `s` directly onto `a'` using the monotone factorization through `⦋m⦌`.
    let suppIdx : Finset (Fin (n.len + 1)) := s.weights.support
    have hSuppNe : suppIdx.Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      have htot := s.total
      rw [Finsupp.sum, show s.weights.support = ∅ from hE, Finset.sum_empty] at htot
      exact zero_ne_one htot
    let k_dim : ℕ := suppIdx.card - 1
    have hkcard : suppIdx.card = k_dim + 1 := by have := Finset.card_pos.2 hSuppNe; omega
    let eK := suppIdx.orderIsoOfFin hkcard
    let incK : ⦋k_dim⦌ ⟶ n := SimplexCategory.Hom.mk ⟨fun r ↦ (eK r).1, fun _ _ h ↦ eK.monotone h⟩
    let sK : StdSimplex ℝ (Fin (k_dim + 1)) :=
      ⟨Finsupp.equivFunOnFinite.symm (fun r ↦ s.weights (eK r).1),
        fun r ↦ s.nonneg _,
        by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          change ∑ r : Fin (k_dim + 1), s.weights (eK r).1 = 1
          have htot := s.total; rw [Finsupp.sum] at htot; rw [← htot]
          refine Finset.sum_bij (fun r _ ↦ (eK r).1) (fun r _ ↦ (eK r).2)
            (fun _ _ _ _ h ↦ eK.injective (Subtype.ext h))
            (fun j hj ↦ ⟨eK.symm ⟨j, hj⟩, Finset.mem_univ _,
              congrArg Subtype.val (eK.apply_symm_apply ⟨j, hj⟩)⟩)
            (fun _ _ ↦ rfl)⟩
    have hsK_map : sK.map incK.toOrderHom = s := by
      apply StdSimplex.weights_inj.1; ext j
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
      by_cases hj : j ∈ suppIdx
      · change ∑ r : Fin (k_dim + 1), (if (eK r).1 = j then s.weights (eK r).1 else 0) = s.weights j
        rw [Finset.sum_eq_single (eK.symm ⟨j, hj⟩)]
        · simp
        · intro r _ hr
          have hne : (eK r).1 ≠ j := fun h ↦ hr (eK.injective (Subtype.ext (h.trans
            (congrArg Subtype.val (eK.apply_symm_apply ⟨j, hj⟩)).symm)))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change ∑ r : Fin (k_dim + 1), (if (eK r).1 = j then s.weights (eK r).1 else 0) = s.weights j
        have hzero : s.weights j = 0 := Finsupp.notMem_support_iff.1 hj
        rw [hzero]; apply Finset.sum_eq_zero; intro r _
        have hne : (eK r).1 ≠ j := fun h ↦ hj (h ▸ (eK r).2)
        simp [hne]
    have hKmemS : ∀ r : Fin (k_dim + 1), cellVertices ι a (eK r).1 ∈ S := fun r ↦ by
      rw [hS, Finsupp.mem_support_iff, StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
      have hpos : 0 < s.weights (eK r).1 :=
        lt_of_le_of_ne (s.nonneg _) (Ne.symm (Finsupp.mem_support_iff.1 (eK r).2))
      have hle : s.weights (eK r).1 ≤ ∑ j : Fin (n.len + 1),
          (if cellVertices ι a j = cellVertices ι a (eK r).1 then s.weights j else 0) := by
        calc s.weights (eK r).1
            = (if cellVertices ι a (eK r).1 = cellVertices ι a (eK r).1 then s.weights (eK r).1 else 0) := by simp
          _ ≤ _ := Finset.single_le_sum (f := fun j ↦
                if cellVertices ι a j = cellVertices ι a (eK r).1 then s.weights j else 0)
                (fun j _ ↦ by
                  by_cases h : cellVertices ι a j = cellVertices ι a (eK r).1 <;> simp [h])
                (Finset.mem_univ (eK r).1)
      exact ne_of_gt (lt_of_lt_of_le hpos hle)
    let projK : ⦋k_dim⦌ ⟶ ⦋m⦌ :=
      SimplexCategory.Hom.mk
        ⟨fun r ↦ eS.symm ⟨cellVertices ι a (eK r).1, hKmemS r⟩,
          fun _ _ h ↦ eS.symm.monotone ((orderedSimplexEquiv n ((ι.app (op W)).app (op n) a)).monotone
            (eK.monotone h))⟩
    have hMapEq : (F.obj (op W)).map incK.op a = (F.obj (op W)).map projK.op a' := by
      have hMono : Mono ((ι.app (op W)).app (op ⦋k_dim⦌)) := inferInstance
      apply (mono_iff_injective _).1 hMono
      apply (orderedSimplexEquiv ⦋k_dim⦌).injective
      ext r
      change cellVertices ι ((F.obj (op W)).map incK.op a) r =
        cellVertices ι ((F.obj (op W)).map projK.op a') r
      rw [cellVertices_map, cellVertices_map]
      change cellVertices ι a (eK r).1 = cellVertices ι a' (eS.symm ⟨cellVertices ι a (eK r).1, hKmemS r⟩)
      rw [ha'Verts]
      exact (congrArg Subtype.val (eS.apply_symm_apply ⟨cellVertices ι a (eK r).1, hKmemS r⟩)).symm
    have hsK_proj : sK.map projK.toOrderHom = s' := by
      apply StdSimplex.weights_inj.1; ext i
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
      change ∑ r : Fin (k_dim + 1),
          (if eS.symm ⟨cellVertices ι a (eK r).1, hKmemS r⟩ = i then s.weights (eK r).1 else 0) =
        (s.map (cellVertices ι a)).weights (eS i).1
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
      have hSub : ∑ j : Fin (n.len + 1), (if cellVertices ι a j = (eS i).1 then s.weights j else 0) =
          ∑ j ∈ suppIdx, (if cellVertices ι a j = (eS i).1 then s.weights j else 0) :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
          simp [Finsupp.notMem_support_iff.1 hj]).symm
      rw [hSub]
      refine Finset.sum_bij (fun r _ ↦ (eK r).1) (fun r _ ↦ (eK r).2)
        (fun _ _ _ _ h ↦ eK.injective (Subtype.ext h))
        (fun j hj ↦ ⟨eK.symm ⟨j, hj⟩, Finset.mem_univ _,
          congrArg Subtype.val (eK.apply_symm_apply ⟨j, hj⟩)⟩) ?_
      intro r _
      have hiff : eS.symm ⟨cellVertices ι a (eK r).1, hKmemS r⟩ = i ↔
          cellVertices ι a (eK r).1 = (eS i).1 := by
        constructor
        · intro h; rw [← h]
          exact (congrArg Subtype.val (eS.apply_symm_apply ⟨cellVertices ι a (eK r).1, hKmemS r⟩)).symm
        · intro h; apply eS.injective; apply Subtype.ext
          exact (congrArg Subtype.val (eS.apply_symm_apply ⟨cellVertices ι a (eK r).1, hKmemS r⟩)).trans h
      simp [hiff]
    refine ⟨m, hcard, a', s', ?_, ha'Verts, fun _ ↦ rfl⟩
    calc RelativeRealization.ι F W n a (x, s)
        = RelativeRealization.ι F W n a (x, sK.map incK.toOrderHom) := by rw [hsK_map]
      _ = RelativeRealization.ι F W ⦋k_dim⦌ ((F.obj (op W)).map incK.op a) (x, sK) :=
          (RelativeRealization.ι_simplex F W incK a x sK).symm
      _ = RelativeRealization.ι F W ⦋k_dim⦌ ((F.obj (op W)).map projK.op a') (x, sK) := by
          rw [hMapEq]
      _ = RelativeRealization.ι F W ⦋m⦌ a' (x, sK.map projK.toOrderHom) :=
          RelativeRealization.ι_simplex F W projK a' x sK
      _ = RelativeRealization.ι F W ⦋m⦌ a' (x, s') := by rw [hsK_proj]
  induction z₁ using Quot.ind with | _ c₁ =>
  induction z₂ using Quot.ind with | _ c₂ =>
  rcases c₁ with ⟨⟨W₁, n₁, a₁⟩, ⟨x₁, s₁⟩⟩
  rcases c₂ with ⟨⟨W₂, n₂, a₂⟩, ⟨x₂, s₂⟩⟩
  change x₁.1 = x₂.1 at hb
  change s₁.map (cellVertices ι a₁) = s₂.map (cellVertices ι a₂) at hw
  let S : Finset V := (s₁.map (cellVertices ι a₁)).weights.support
  obtain ⟨m₁, hc₁, a₁', s₁', h₁, hv₁, hw₁⟩ := reduce S W₁ n₁ a₁ x₁ s₁ rfl
  obtain ⟨m₂, hc₂, a₂', s₂', h₂, hv₂, hw₂⟩ := reduce S W₂ n₂ a₂ x₂ s₂ (congrArg (fun u ↦ u.weights.support) hw)
  have hm : m₁ = m₂ := by omega
  subst hm
  have hsEq : s₁' = s₂' := by
    apply StdSimplex.weights_inj.1; ext i
    rw [hw₁, hw₂, hw]
  let W₁₂ : B := ⟨W₁.1 ⊓ W₂.1, hInter2 W₁ W₂⟩
  let x₁₂ : W₁₂.1 := ⟨x₁.1, x₁.2, hb.symm ▸ x₂.2⟩
  let k₁ : W₁₂ ⟶ W₁ := homOfLE (fun _ h ↦ h.1)
  let k₂ : W₁₂ ⟶ W₂ := homOfLE (fun _ h ↦ h.2)
  have haEq : (F.map k₁.op).app (op ⦋m₁⦌) a₁' = (F.map k₂.op).app (op ⦋m₁⦌) a₂' := by
    have hMono : Mono ((ι.app (op W₁₂)).app (op ⦋m₁⦌)) := inferInstance
    apply (mono_iff_injective _).1 hMono
    apply (orderedSimplexEquiv ⦋m₁⦌).injective
    ext i
    change cellVertices ι ((F.map k₁.op).app (op ⦋m₁⦌) a₁') i =
      cellVertices ι ((F.map k₂.op).app (op ⦋m₁⦌) a₂') i
    rw [cellVertices_restrict, cellVertices_restrict, hv₁, hv₂]
  calc Quot.mk _ ⟨⟨W₁, n₁, a₁⟩, (x₁, s₁)⟩
      = RelativeRealization.ι F W₁ ⦋m₁⦌ a₁' (x₁, s₁') := h₁
    _ = RelativeRealization.ι F W₁₂ ⦋m₁⦌ ((F.map k₁.op).app (op ⦋m₁⦌) a₁') (x₁₂, s₁') :=
        (RelativeRealization.ι_restrict F k₁ ⦋m₁⦌ a₁' x₁₂ s₁').symm
    _ = RelativeRealization.ι F W₁₂ ⦋m₁⦌ ((F.map k₂.op).app (op ⦋m₁⦌) a₂') (x₁₂, s₂') := by
        rw [haEq, hsEq]
    _ = RelativeRealization.ι F W₂ ⦋m₁⦌ a₂' (⟨x₁.1, hb.symm ▸ x₂.2⟩, s₂') :=
        RelativeRealization.ι_restrict F k₂ ⦋m₁⦌ a₂' x₁₂ s₂'
    _ = RelativeRealization.ι F W₂ ⦋m₁⦌ a₂' (x₂, s₂') := by
        congr 2; exact Subtype.ext hb
    _ = Quot.mk _ ⟨⟨W₂, n₂, a₂⟩, (x₂, s₂)⟩ := h₂.symm

theorem base_mem_support_of_pos_weights {V₀ : Finset V} {U : B}
    (hU : ∀ U' : B, U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U')))
    (z : RelativeRealization.Space F)
    (hpos : ∀ v ∈ V₀, 0 < (relWeights ι z).weights v) :
    RelativeRealization.base F z ∈ U.1 := by
  induction z using Quot.ind with | _ c =>
  rcases c with ⟨⟨W, n, a⟩, ⟨x, s⟩⟩
  change x.1 ∈ U.1
  have hWU : W ≤ U := (hU W).2 (fun m s_ord hs_ord ↦ by
    have hV₀sub : ∀ v ∈ V₀, v ∈ Set.range (cellVertices ι a) := fun v hv ↦
      relWeights_support_subset_range ι a s v (ne_of_gt (hpos v hv))
    let pre (v : V) (hv : v ∈ V₀) : Finset (Fin (n.len + 1)) :=
      Finset.univ.filter (fun j ↦ cellVertices ι a j = v)
    have hPreNe : ∀ v (hv : v ∈ V₀), (pre v hv).Nonempty := fun v hv ↦ by
      obtain ⟨j, hj⟩ := hV₀sub v hv
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    let θFun : Fin (m.unop.len + 1) → Fin (n.len + 1) := fun k ↦
      (pre (orderedSimplexEquiv m.unop s_ord k) (hs_ord k)).min'
        (hPreNe _ (hs_ord k))
    have hθSpec : ∀ k, cellVertices ι a (θFun k) = orderedSimplexEquiv m.unop s_ord k := fun k ↦
      (Finset.mem_filter.1 (Finset.min'_mem _ (hPreNe _ (hs_ord k)))).2
    have hθMono : Monotone θFun := by
      intro k₁ k₂ hk
      by_contra hlt; push Not at hlt
      have hMonoA : Monotone (cellVertices ι a) :=
        (orderedSimplexEquiv n ((ι.app (op W)).app (op n) a)).monotone
      have hle : orderedSimplexEquiv m.unop s_ord k₂ ≤ orderedSimplexEquiv m.unop s_ord k₁ := by
        rw [← hθSpec k₂, ← hθSpec k₁]; exact hMonoA hlt.le
      have hge : orderedSimplexEquiv m.unop s_ord k₁ ≤ orderedSimplexEquiv m.unop s_ord k₂ :=
        (orderedSimplexEquiv m.unop s_ord).monotone hk
      have hEq : orderedSimplexEquiv m.unop s_ord k₁ = orderedSimplexEquiv m.unop s_ord k₂ :=
        le_antisymm hge hle
      have hEqMin : θFun k₁ = θFun k₂ := by
        dsimp only [θFun]
        have hPreEq : pre (orderedSimplexEquiv m.unop s_ord k₁) (hs_ord k₁) =
            pre (orderedSimplexEquiv m.unop s_ord k₂) (hs_ord k₂) := by
          ext j; simp [pre, hEq]
        congr 1
      exact ne_of_lt hlt hEqMin.symm
    let θ : m.unop ⟶ n := SimplexCategory.Hom.mk ⟨θFun, hθMono⟩
    refine ⟨(F.obj (op W)).map θ.op a, ?_⟩
    apply (orderedSimplexEquiv m.unop).injective
    ext k
    change cellVertices ι ((F.obj (op W)).map θ.op a) k = orderedSimplexEquiv m.unop s_ord k
    rw [cellVertices_map]
    exact hθSpec k)
  exact hWU x.2

private def straightDomain {P : Type v} [TopologicalSpace P] {V₀ : Finset V}
    (C : V₀ → Set P) : Set (RelativeRealization.Space F × (P × I)) :=
  Set.ofPred fun q ↦ ∀ v : V₀, q.2.1 ∈ C v → 0 < (relWeights ι q.1).weights v.1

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

/-- Universal continuous straight-line homotopy inside `RelativeRealization.Space F` for any
locally compact parameter space `P` and finite target vertex set `V₀`. -/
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
  have hπ : Topology.IsQuotientMap π := isQuotientMap_prod_left isQuotientMap_quot_mk
  have hΩ : IsOpen (straightDomain ι C) := isOpen_straightDomain ι C hC
  have hπΩ : Topology.IsQuotientMap (fun q : π ⁻¹' (straightDomain ι C) ↦
      (⟨π q.1, q.2⟩ : straightDomain ι C)) :=
    isQuotientMap_restrictPreimage_of_isOpen hπ hΩ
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
    apply StdSimplex.weights_inj.1; ext w
    rw [StdSimplex.weights_map, StdSimplex.weights_map,
      mapDomain_apply_eq_sum, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]),
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
    change ∑ j : Fin (i.2.1.len + 1),
        (if cellVertices ι i.2.2 j = w then
          (∑ v : V₀, if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
            if Classical.choose hv = j then (b p).weights v else 0 else 0) else 0) =
      ∑ v : V₀, if v.1 = w then (b p).weights v else 0
    have hL : ∀ j : Fin (i.2.1.len + 1),
        (if cellVertices ι i.2.2 j = w then
          (∑ v : V₀, if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
            if Classical.choose hv = j then (b p).weights v else 0 else 0) else 0) =
        ∑ v : V₀, if cellVertices ι i.2.2 j = w then
          (if hv : v.1 ∈ Set.range (cellVertices ι i.2.2) then
            if Classical.choose hv = j then (b p).weights v else 0 else 0) else 0 :=
      fun j ↦ by split_ifs <;> simp
    simp_rw [hL]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v.1 ∈ Set.range (cellVertices ι i.2.2)
    · have hspec : cellVertices ι i.2.2 (Classical.choose hv) = v.1 := Classical.choose_spec hv
      rw [Finset.sum_eq_single (Classical.choose hv)]
      · simp [hv, hspec]
      · intro j _ hj; simp [hv, Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hzero : (b p).weights v = 0 := by
        by_contra hne
        exact hv (h v (lt_of_le_of_ne ((b p).nonneg v) (Ne.symm hne)))
      simp [hv, hzero]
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
          have ht : ∑ j, (cellTarget i p hsupp).weights j = 1 := by
            have := (cellTarget i p hsupp).total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
          rw [hs, ht]; ring⟩
    RelativeRealization.ι F i.1 i.2.1 i.2.2 (x, w)
  have hCellBase (q : π ⁻¹' (straightDomain ι C)) :
      RelativeRealization.base F (cellMap q) = RelativeRealization.base F (π q.1).1 := rfl
  have hCellWeights (q : π ⁻¹' (straightDomain ι C)) (v : V) :
      (relWeights ι (cellMap q)).weights v =
        (1 - (q.1.2.2 : ℝ)) * (relWeights ι (π q.1).1).weights v +
          (q.1.2.2 : ℝ) * ((b q.1.2.1).map Subtype.val).weights v := by
    let i := q.1.1.1
    let s := q.1.1.2.2
    let p := q.1.2.1
    let t := q.1.2.2
    have hsupp : ∀ v : V₀, 0 < (b p).weights v → v.1 ∈ Set.range (cellVertices ι i.2.2) :=
      fun v hv ↦ relWeights_support_subset_range ι i.2.2 s v.1
        (ne_of_gt (q.2 v (hbC v p hv)))
    change (Finsupp.mapDomain (cellVertices ι i.2.2)
      ((1 - (t : ℝ)) • s.weights + (t : ℝ) • (cellTarget i p hsupp).weights)) v = _
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hct := congrArg (fun u : StdSimplex ℝ V ↦ u.weights v) (cellTarget_map i p hsupp)
    exact congrArg (fun r ↦ (1 - (t : ℝ)) * (relWeights ι (π q.1).1).weights v + (t : ℝ) * r) hct
  have hCellRespect (q₁ q₂ : π ⁻¹' (straightDomain ι C))
      (hq : (⟨π q₁.1, q₁.2⟩ : straightDomain ι C) = ⟨π q₂.1, q₂.2⟩) :
      cellMap q₁ = cellMap q₂ := by
    have hπeq : π q₁.1 = π q₂.1 := congrArg Subtype.val hq
    have h1 : (π q₁.1).1 = (π q₂.1).1 := congrArg Prod.fst hπeq
    have h2 : q₁.1.2 = q₂.1.2 := congrArg (fun z : RelativeRealization.Space F × (P × I) ↦ z.2) hπeq
    apply relSpace_ext ι hInter2
    · rw [hCellBase, hCellBase, h1]
    · apply StdSimplex.weights_inj.1; ext v
      rw [hCellWeights, hCellWeights, h1, h2]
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
          let V' : ∀ i : RelativeRealization.Index F,
              Set ((i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × (P × I)) :=
            fun i ↦ Classical.choose (hU i)
          have hVopen : ∀ i, IsOpen (V' i) := fun i ↦ (Classical.choose_spec (hU i)).1
          have hVeq : ∀ i, Subtype.val ⁻¹' (V' i) = Sigma.mk i ⁻¹' U :=
            fun i ↦ (Classical.choose_spec (hU i)).2
          refine ⟨Set.ofPred fun p ↦ p.2 ∈ V' p.1, fun i ↦ hVopen i, ?_⟩
          ext ⟨i, z, hz⟩
          change z ∈ V' i ↔ (⟨i, z, hz⟩ : SType) ∈ U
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
        apply continuous_pi; intro j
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
        have hterm : ∀ v : V₀, Continuous (term v) := fun v ↦ by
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
  let HFun : straightDomain ι C → RelativeRealization.Space F := fun q ↦
    cellMap (Classical.choose (hπΩ.surjective q))
  have hHComp : ∀ q : π ⁻¹' (straightDomain ι C), HFun ⟨π q.1, q.2⟩ = cellMap q := fun q ↦
    hCellRespect _ q (Classical.choose_spec (hπΩ.surjective ⟨π q.1, q.2⟩))
  have hHCont : Continuous HFun := by
    rw [hπΩ.continuous_iff]
    exact hCellCont.congr (fun q ↦ (hHComp q).symm)
  refine ⟨⟨HFun, hHCont⟩, fun q ↦ ?_, fun q v ↦ ?_⟩
  · obtain ⟨q', hq'⟩ := hπΩ.surjective q; rw [← hq']
    exact (congrArg (RelativeRealization.base F) (hHComp q')).trans (hCellBase q')
  · obtain ⟨q', hq'⟩ := hπΩ.surjective q; rw [← hq']
    exact (congrArg (fun z ↦ (relWeights ι z).weights v) (hHComp q')).trans (hCellWeights q' v)

/-- **Universal continuous straight-line homotopy for arbitrary topological spaces `Z`** (not
requiring local compactness of `Z`). Given `g : C(Z, |F|_Y)`, a locally finite open family
`O' : V → Set Z`, continuous nonneg functions `g' : V → C(Z, ℝ)` summing to `1` with
`tsupport (g' v) ⊆ O' v` and `O' v ⊆ { z | 0 < (relWeights ι (g z)).weights v }`, and any
continuous time function `α : C(I, I)`, there exists a continuous homotopy `G : C(Z × I, |F|_Y)`
preserving `base F` and linearly interpolating from `g` to `g'` with parameter `α t`. -/
theorem exists_locallyFinite_straightHomotopy [Mono ι]
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    {Z : Type v} [TopologicalSpace Z]
    (g : C(Z, RelativeRealization.Space F))
    (O' : V → Set Z) (hO'open : ∀ v, IsOpen (O' v)) (hO'lf : LocallyFinite O')
    (g' : V → C(Z, ℝ)) (hg'nonneg : ∀ v z, 0 ≤ g' v z)
    (hg'supp : ∀ v, tsupport (g' v) ⊆ O' v)
    (hg'sum : ∀ z, (∑' v : V, g' v z) = 1)
    (hO'pos : ∀ v z, z ∈ O' v → 0 < (relWeights ι (g z)).weights v)
    (α : C(I, I)) :
    ∃ G : C(Z × I, RelativeRealization.Space F),
      (∀ z t, RelativeRealization.base F (G (z, t)) = RelativeRealization.base F (g z)) ∧
      (∀ z t v, (relWeights ι (G (z, t))).weights v =
        (1 - (α t : ℝ)) * (relWeights ι (g z)).weights v + (α t : ℝ) * g' v z) := by
  classical
  -- For any `z₀ : Z`, construct a continuous local homotopy on an open neighborhood `N' z₀ × I`
  -- by factoring through the compact Hausdorff mask space `S_V₀` and `exists_straightHomotopy`.
  have hLocal : ∀ z₀ : Z,
      ∃ (N : Set Z) (_ : IsOpen N) (_ : z₀ ∈ N) (G_N : C(N × I, RelativeRealization.Space F)),
        (∀ z t, RelativeRealization.base F (G_N (z, t)) = RelativeRealization.base F (g z.1)) ∧
        (∀ z t v, (relWeights ι (G_N (z, t))).weights v =
          (1 - (α t : ℝ)) * (relWeights ι (g z.1)).weights v + (α t : ℝ) * g' v z.1) := by
    intro z₀
    obtain ⟨U₀, hU₀nhds, hU₀fin⟩ := hO'lf z₀
    obtain ⟨N₀, hN₀sub, hN₀open, hz₀N₀⟩ := mem_nhds_iff.1 hU₀nhds
    let V₀ : Finset V := hU₀fin.toFinset
    have hZeroOutside : ∀ (z : Z), z ∈ N₀ → ∀ v ∉ V₀, g' v z = 0 := by
      intro z hz v hv
      by_contra hne
      have hzO : z ∈ O' v := hg'supp v (subset_tsupport _ hne)
      exact hv (hU₀fin.mem_toFinset.2 ⟨z, hzO, hN₀sub hz⟩)
    let mask₀ : V₀ → Bool := fun v ↦ decide (z₀ ∈ O' v.1)
    let N : Set Z :=
      N₀ ∩ (⋂ (v : V₀) (_ : z₀ ∈ O' v.1), O' v.1) ∩
        (⋂ (v : V₀) (_ : z₀ ∉ O' v.1), (tsupport (g' v.1))ᶜ)
    have hNopen : IsOpen N :=
      (hN₀open.inter (isOpen_iInter_of_finite fun (v : V₀) ↦ isOpen_iInter_of_finite fun _ ↦ hO'open v.1)).inter
        (isOpen_iInter_of_finite fun (v : V₀) ↦ isOpen_iInter_of_finite fun _ ↦ (isClosed_tsupport _).isOpen_compl)
    have hz₀N : z₀ ∈ N := by
      refine ⟨⟨hz₀N₀, Set.mem_iInter₂.2 fun _ hv ↦ hv⟩, Set.mem_iInter₂.2 fun v hv hts ↦ hv (hg'supp v.1 hts)⟩
    -- Compact Hausdorff mask space `MaskSpace := { (w, m) : StdSimplex ℝ V₀ × (V₀ → Bool) // ... }`.
    let MaskSpace := { p : StdSimplex ℝ V₀ × (V₀ → Bool) // ∀ v : V₀, 0 < p.1.weights v → p.2 v = true }
    have : CompactSpace (StdSimplex ℝ V₀) := StdSimplex.compactSpace ℝ V₀
    have : T2Space (StdSimplex ℝ V₀) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ V₀).t2Space
    have hClosedMask : IsClosed (Set.ofPred fun p : StdSimplex ℝ V₀ × (V₀ → Bool) ↦
        ∀ v : V₀, 0 < p.1.weights v → p.2 v = true) := by
      have hEq : (Set.ofPred fun p : StdSimplex ℝ V₀ × (V₀ → Bool) ↦
          ∀ v : V₀, 0 < p.1.weights v → p.2 v = true) =
          ⋂ v : V₀, ((fun p : StdSimplex ℝ V₀ × (V₀ → Bool) ↦ p.1.weights v) ⁻¹' {0}) ∪
            ((fun p : StdSimplex ℝ V₀ × (V₀ → Bool) ↦ p.2 v) ⁻¹' {true}) := by
        ext ⟨w, m⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_preimage,
          Set.mem_singleton_iff]
        refine forall_congr' fun v ↦ ?_
        constructor
        · intro h
          by_cases hw : w.weights v = 0
          · exact Or.inl hw
          · exact Or.inr (h (lt_of_le_of_ne (w.nonneg v) (Ne.symm hw)))
        · rintro (hw | hm) hpos
          · linarith
          · exact hm
      rw [hEq]
      exact isClosed_iInter fun v ↦
        (isClosed_singleton.preimage ((StdSimplex.continuous_weights_apply ℝ v).comp continuous_fst)).union
          (isClosed_singleton.preimage ((continuous_apply v).comp continuous_snd))
    have : CompactSpace MaskSpace := isCompact_iff_compactSpace.1 hClosedMask.isCompact
    have : T2Space MaskSpace := inferInstance
    have : LocallyCompactSpace MaskSpace := inferInstance
    let bMask : C(MaskSpace, StdSimplex ℝ V₀) :=
      ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩
    let CMask (v : V₀) : Set MaskSpace := Set.ofPred fun p ↦ p.1.2 v = true
    have hCMaskClosed : ∀ v : V₀, IsClosed (CMask v) := fun v ↦
      isClosed_singleton.preimage ((continuous_apply v).comp (continuous_snd.comp continuous_subtype_val))
    have hbCMask : ∀ (v : V₀) (p : MaskSpace), 0 < (bMask p).weights v → p ∈ CMask v :=
      fun v p hv ↦ p.2 v hv
    obtain ⟨H, hHbase, hHweights⟩ :=
      exists_straightHomotopy ι hInter2 bMask CMask hCMaskClosed hbCMask
    -- Map `N × I` continuously into `straightDomain ι CMask`.
    let wN (z : N) : StdSimplex ℝ V₀ :=
      ⟨Finsupp.equivFunOnFinite.symm (fun v : V₀ ↦ g' v.1 z.1),
        fun v ↦ hg'nonneg v.1 z.1,
        by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          change ∑ v : V₀, g' v.1 z.1 = 1
          rw [Finset.sum_coe_sort V₀ (fun v ↦ g' v z.1)]
          exact (tsum_eq_sum (s := V₀) (fun v hv ↦ hZeroOutside z.1 z.2.1.1 v hv)).symm.trans (hg'sum z.1)⟩
    have hwNCont : Continuous wN := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ V₀).continuous_iff]
      exact continuous_pi fun v ↦ (g' v.1).continuous.comp continuous_subtype_val
    have hMaskProp : ∀ (z : N) (v : V₀), 0 < (wN z).weights v → mask₀ v = true := by
      intro z v hv
      dsimp only [mask₀]
      rw [decide_eq_true_iff]
      by_contra hnot
      have hNotTs : z.1 ∉ tsupport (g' v.1) := Set.mem_iInter₂.1 z.2.2 v hnot
      have hzero : g' v.1 z.1 = 0 := image_eq_zero_of_notMem_tsupport hNotTs
      change 0 < g' v.1 z.1 at hv
      linarith
    let toMask : C(N, MaskSpace) :=
      ⟨fun z ↦ ⟨(wN z, mask₀), hMaskProp z⟩,
        Continuous.subtype_mk (hwNCont.prodMk continuous_const) _⟩
    have hInDom : ∀ q : N × I, (g q.1.1, (toMask q.1, α q.2)) ∈ straightDomain ι CMask := by
      intro q v hv
      change mask₀ v = true at hv
      have hz₀O : z₀ ∈ O' v.1 := decide_eq_true_iff.1 hv
      have hqO : q.1.1 ∈ O' v.1 := Set.mem_iInter₂.1 q.1.2.1.2 v hz₀O
      exact hO'pos v.1 q.1.1 hqO
    let toDom : C(N × I, straightDomain ι CMask) :=
      ⟨fun q ↦ ⟨(g q.1.1, (toMask q.1, α q.2)), hInDom q⟩,
        Continuous.subtype_mk
          ((g.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            ((toMask.continuous.comp continuous_fst).prodMk (α.continuous.comp continuous_snd)))
          hInDom⟩
    refine ⟨N, hNopen, hz₀N, H.comp toDom, fun z t ↦ hHbase (toDom (z, t)), fun z t v ↦ ?_⟩
    change (relWeights ι (H (toDom (z, t)))).weights v = _
    rw [hHweights (toDom (z, t)) v]
    congr 1
    congr 1
    change ((wN z).map Subtype.val).weights v = g' v z.1
    rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
    by_cases hv : v ∈ V₀
    · change ∑ w : V₀, (if w.1 = v then g' w.1 z.1 else 0) = g' v z.1
      rw [Finset.sum_eq_single (⟨v, hv⟩ : V₀)]
      · simp
      · intro w _ hw; simp [show w.1 ≠ v from fun h ↦ hw (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hZeroOutside z.1 z.2.1.1 v hv]
      apply Finset.sum_eq_zero; intro w _
      simp [show w.1 ≠ v from fun h ↦ hv (h ▸ w.2)]
  -- Glue the local continuous homotopies via uniqueness (`relSpace_ext`).
  choose N hNopen hzN G_N hGNbase hGNweights using hLocal
  let GFun (q : Z × I) : RelativeRealization.Space F := G_N q.1 (⟨q.1, hzN q.1⟩, q.2)
  have hGFunBase : ∀ z t, RelativeRealization.base F (GFun (z, t)) = RelativeRealization.base F (g z) :=
    fun z t ↦ hGNbase z ⟨z, hzN z⟩ t
  have hGFunWeights : ∀ z t v, (relWeights ι (GFun (z, t))).weights v =
      (1 - (α t : ℝ)) * (relWeights ι (g z)).weights v + (α t : ℝ) * g' v z :=
    fun z t v ↦ hGNweights z ⟨z, hzN z⟩ t v
  have hGCont : Continuous GFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z₀, t₀⟩
    let S_open : Set (Z × I) := (N z₀) ×ˢ (Set.univ : Set I)
    have hOpenProd : IsOpen S_open := (hNopen z₀).prod isOpen_univ
    have hMemProd : (z₀, t₀) ∈ S_open := ⟨hzN z₀, trivial⟩
    have hOn : ContinuousOn GFun S_open := by
      rw [continuousOn_iff_continuous_domRestrict]
      let toSub : C(S_open, (N z₀) × I) :=
        ⟨fun q ↦ (⟨q.1.1, q.2.1⟩, q.1.2),
          ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun q ↦ q.2.1)).prodMk
            (continuous_snd.comp continuous_subtype_val)⟩
      have hEq : S_open.domRestrict GFun = (G_N z₀).comp toSub := by
        funext q
        apply relSpace_ext ι hInter2
        · exact (hGFunBase q.1.1 q.1.2).trans (hGNbase z₀ ⟨q.1.1, q.2.1⟩ q.1.2).symm
        · apply StdSimplex.weights_inj.1; ext v
          exact (hGFunWeights q.1.1 q.1.2 v).trans (hGNweights z₀ ⟨q.1.1, q.2.1⟩ q.1.2 v).symm
      rw [hEq]
      exact ((G_N z₀).comp toSub).continuous
    exact hOn.continuousAt (hOpenProd.mem_nhds hMemProd)
  exact ⟨⟨GFun, hGCont⟩, hGFunBase, hGFunWeights⟩

end SubOrderedSimplexSpace

/-- **Locally-finite-support reconstruction into `|cellularPresheafOfSupport U|_Y`.**
Given ANY topological space `Z`, a continuous map `π : C(Z, Y)`, continuous nonneg functions
`φ : V → C(Z, ℝ)` summing to `1`, and a locally finite open family `O : V → Set Z` such that
`tsupport (φ v) ⊆ O v` and `⋂ v ∈ V₀, O v ⊆ π ⁻¹' (U V₀).1` for every finite `V₀ : Finset V`,
there exists a continuous map `f : C(Z, |cellularPresheafOfSupport U|_Y)` realizing `(π, φ)`. -/
theorem exists_continuous_of_locallyFiniteSupport
    {Y : TopCat.{u}} {B : Set (Opens Y)}
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    {V : Type u} [LinearOrder V] (U : Finset V → B)
    (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    {Z : Type v} [TopologicalSpace Z]
    (π : C(Z, Y)) (φ : V → C(Z, ℝ)) (hφnonneg : ∀ v z, 0 ≤ φ v z)
    (hφsum : ∀ z, (∑' v : V, φ v z) = 1)
    (O : V → Set Z) (hOopen : ∀ v, IsOpen (O v)) (hOlf : LocallyFinite O)
    (hOsupp : ∀ v, tsupport (φ v) ⊆ O v)
    (hOinter : ∀ V₀ : Finset V, (⋂ v ∈ V₀, O v) ⊆ π ⁻¹' (U V₀).1) :
    let F := cellularPresheafOfSupport U hAnti
    let ι := cellularPresheafOfSupport_ι U hAnti
    ∃ f : C(Z, RelativeRealization.Space F),
      (∀ z, RelativeRealization.base F (f z) = π z) ∧
      (∀ z v, (relWeights ι (f z)).weights v = φ v z) := by
  classical
  let F := cellularPresheafOfSupport U hAnti
  let ι := cellularPresheafOfSupport_ι U hAnti
  have : Mono ι := mono_cellularPresheafOfSupport_ι U hAnti
  have hLocal : ∀ z₀ : Z,
      ∃ (N : Set Z) (_ : IsOpen N) (_ : z₀ ∈ N) (f_N : C(N, RelativeRealization.Space F)),
        (∀ z, RelativeRealization.base F (f_N z) = π z.1) ∧
        (∀ z v, (relWeights ι (f_N z)).weights v = φ v z.1) := by
    intro z₀
    obtain ⟨U₀, hU₀nhds, hU₀fin⟩ := hOlf z₀
    obtain ⟨N₀, hN₀sub, hN₀open, hz₀N₀⟩ := mem_nhds_iff.1 hU₀nhds
    let Vz : Finset V := hU₀fin.toFinset
    let Vz' : Finset V := Vz.filter (fun v ↦ z₀ ∈ O v)
    have hVz'ne : Vz'.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hZero : ∀ v : V, φ v z₀ = 0 := fun v ↦ by
        by_contra hne
        have hzO : z₀ ∈ O v := hOsupp v (subset_tsupport _ hne)
        have hvVz : v ∈ Vz := hU₀fin.mem_toFinset.2 ⟨z₀, hzO, hN₀sub hz₀N₀⟩
        have hvVz' : v ∈ Vz' := Finset.mem_filter.2 ⟨hvVz, hzO⟩
        rw [hE] at hvVz'; exact Finset.notMem_empty _ hvVz'
      have h1 := hφsum z₀
      simp [hZero] at h1
    let N : Set Z :=
      N₀ ∩ (⋂ v ∈ Vz', O v) ∩ (⋂ v ∈ Vz \ Vz', (tsupport (φ v))ᶜ)
    have hNopen : IsOpen N :=
      (hN₀open.inter (isOpen_biInter_finset fun v _ ↦ hOopen v)).inter
        (isOpen_biInter_finset fun v _ ↦ (isClosed_tsupport _).isOpen_compl)
    have hz₀N : z₀ ∈ N := by
      refine ⟨⟨hz₀N₀, Set.mem_iInter₂.2 fun v hv ↦ (Finset.mem_filter.1 hv).2⟩,
        Set.mem_iInter₂.2 fun v hv hts ↦ ?_⟩
      have hv1 : v ∈ Vz := (Finset.mem_sdiff.1 hv).1
      have hv2 : v ∉ Vz' := (Finset.mem_sdiff.1 hv).2
      exact hv2 (Finset.mem_filter.2 ⟨hv1, hOsupp v hts⟩)
    have hZeroOff : ∀ z ∈ N, ∀ v ∉ Vz', φ v z = 0 := by
      intro z hz v hv
      by_cases hvVz : v ∈ Vz
      · have hNotTs : z ∉ tsupport (φ v) := Set.mem_iInter₂.1 hz.2 v (Finset.mem_sdiff.2 ⟨hvVz, hv⟩)
        exact image_eq_zero_of_notMem_tsupport hNotTs
      · by_contra hne
        exact hvVz (hU₀fin.mem_toFinset.2 ⟨z, hOsupp v (subset_tsupport _ hne), hN₀sub hz.1.1⟩)
    have hcard : Vz'.card = (Vz'.card - 1) + 1 := by have := Finset.card_pos.2 hVz'ne; omega
    let eV := Vz'.orderIsoOfFin hcard
    let x_ord : (orderedSimplex V) _⦋Vz'.card - 1⦌ :=
      (orderedSimplexEquiv ⦋Vz'.card - 1⦌).symm ⟨fun i ↦ (eV i).1, fun _ _ h ↦ eV.monotone h⟩
    have hVertsEq : orderedSimplexVertices x_ord = Vz' := by
      ext v
      simp only [orderedSimplexVertices, Finset.mem_image, Finset.mem_univ, true_and, x_ord,
        Equiv.apply_symm_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eV i).2,
        fun hv ↦ ⟨eV.symm ⟨v, hv⟩, congrArg Subtype.val (eV.apply_symm_apply ⟨v, hv⟩)⟩⟩
    let aCell : (F.obj (op (U Vz'))) _⦋Vz'.card - 1⦌ := ⟨x_ord, by rw [hVertsEq]⟩
    have hPiMem : ∀ z : N, π z.1 ∈ (U Vz').1 := fun z ↦ hOinter Vz' z.2.1.2
    let wCell (z : N) : StdSimplex ℝ (Fin ((Vz'.card - 1) + 1)) :=
      ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ φ (eV i).1 z.1),
        fun i ↦ hφnonneg _ _,
        by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          change ∑ i : Fin ((Vz'.card - 1) + 1), φ (eV i).1 z.1 = 1
          have hSumEq : ∑ i : Fin ((Vz'.card - 1) + 1), φ (eV i).1 z.1 = ∑ v ∈ Vz', φ v z.1 :=
            Finset.sum_bij (fun i _ ↦ (eV i).1) (fun i _ ↦ (eV i).2)
              (fun _ _ _ _ h ↦ eV.injective (Subtype.ext h))
              (fun v hv ↦ ⟨eV.symm ⟨v, hv⟩, Finset.mem_univ _,
                congrArg Subtype.val (eV.apply_symm_apply ⟨v, hv⟩)⟩)
              (fun _ _ ↦ rfl)
          rw [hSumEq]
          exact (tsum_eq_sum (s := Vz') (fun v hv ↦ hZeroOff z.1 z.2 v hv)).symm.trans (hφsum z.1)⟩
    have hwCellCont : Continuous wCell := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
      exact continuous_pi fun i ↦ (φ (eV i).1).continuous.comp continuous_subtype_val
    let f_N : C(N, RelativeRealization.Space F) :=
      (RelativeRealization.ι F (U Vz') ⦋Vz'.card - 1⦌ aCell).comp
        ⟨fun z ↦ (⟨π z.1, hPiMem z⟩, wCell z),
          ((π.continuous.comp continuous_subtype_val).subtype_mk hPiMem).prodMk hwCellCont⟩
    refine ⟨N, hNopen, hz₀N, f_N, fun z ↦ rfl, fun z v ↦ ?_⟩
    change ((wCell z).map (cellVertices ι aCell)).weights v = φ v z.1
    rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
    change ∑ i : Fin ((Vz'.card - 1) + 1), (if (eV i).1 = v then φ (eV i).1 z.1 else 0) = φ v z.1
    by_cases hv : v ∈ Vz'
    · rw [Finset.sum_eq_single (eV.symm ⟨v, hv⟩)]
      · simp
      · intro i _ hi
        have hne : (eV i).1 ≠ v := fun h ↦ hi (eV.injective (Subtype.ext
          (h.trans (congrArg Subtype.val (eV.apply_symm_apply ⟨v, hv⟩)).symm)))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hZeroOff z.1 z.2 v hv]
      apply Finset.sum_eq_zero; intro i _
      have hne : (eV i).1 ≠ v := fun h ↦ hv (h ▸ (eV i).2)
      simp [hne]
  choose N hNopen hzN f_N hfNbase hfNweights using hLocal
  let fFun (z : Z) : RelativeRealization.Space F := f_N z ⟨z, hzN z⟩
  have hfBase : ∀ z, RelativeRealization.base F (fFun z) = π z := fun z ↦ hfNbase z ⟨z, hzN z⟩
  have hfWeights : ∀ z v, (relWeights ι (fFun z)).weights v = φ v z := fun z v ↦ hfNweights z ⟨z, hzN z⟩ v
  have hfCont : Continuous fFun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    have hOn : ContinuousOn fFun (N z₀) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (N z₀).domRestrict fFun = f_N z₀ := by
        funext z
        apply relSpace_ext ι hInter2
        · exact (hfBase z.1).trans (hfNbase z₀ z).symm
        · apply StdSimplex.weights_inj.1; ext v
          exact (hfWeights z.1 v).trans (hfNweights z₀ z v).symm
      rw [hEq]
      exact (f_N z₀).continuous
    exact hOn.continuousAt ((hNopen z₀).mem_nhds (hzN z₀))
  exact ⟨⟨fFun, hfCont⟩, hfBase, hfWeights⟩

end CellularGeometry

/-! ### Section 3: `Map^0`, Source Erratum Disproof (HTT Lemma 7.1.5.2), and Remark 7.1.5.3 -/

section LocallyFiniteMappingAndErratum

open scoped unitInterval

/-- Continuous projection from `StdSimplex ℝ (Fin (m.len + 1))` to `unitInterval` induced by a
`1`-simplex coordinate `β : Δ[1] _⦋m⦌` (the weight of vertex `1`). -/
@[expose] def simplexTimeMap {m : SimplexCategory} (β : (Δ[1] : SSet.{u}).obj (op m)) :
    C(StdSimplex ℝ (Fin (m.len + 1)), I) where
  toFun w := ⟨(w.map (stdSimplex.objEquiv β).toOrderHom).weights 1,
    (w.map (stdSimplex.objEquiv β).toOrderHom).nonneg 1, by
      have htot := (w.map (stdSimplex.objEquiv β).toOrderHom).total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at htot
      have h0 : 0 ≤ (w.map (stdSimplex.objEquiv β).toOrderHom).weights 0 :=
        (w.map (stdSimplex.objEquiv β).toOrderHom).nonneg 0
      linarith⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_apply (1 : Fin 2)).comp
      ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous.comp
        (StdSimplex.continuous_map ℝ (stdSimplex.objEquiv β).toOrderHom))) _

private theorem simplexTimeMap_map {m l : SimplexCategory} (k : m ⟶ l)
    (β : (Δ[1] : SSet.{u}).obj (op l)) (w : StdSimplex ℝ (Fin (m.len + 1))) :
    simplexTimeMap ((Δ[1] : SSet.{u}).map k.op β) w = simplexTimeMap β (w.map k.toOrderHom) := by
  apply Subtype.ext
  change (w.map ((stdSimplex.objEquiv β).toOrderHom ∘ k.toOrderHom)).weights 1 =
    ((w.map k.toOrderHom).map (stdSimplex.objEquiv β).toOrderHom).weights 1
  rw [StdSimplex.map_map]; rfl

private theorem simplexTimeMap_const_zero {m : SimplexCategory}
    (w : StdSimplex ℝ (Fin (m.len + 1))) :
    simplexTimeMap (stdSimplex.const 1 (0 : Fin 2) (op m)) w = 0 := by
  apply Subtype.ext
  change (w.map (fun _ ↦ (0 : Fin 2))).weights 1 = 0
  rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
    Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
  apply Finset.sum_eq_zero; intro i _
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [h01]

private theorem simplexTimeMap_const_one {m : SimplexCategory}
    (w : StdSimplex ℝ (Fin (m.len + 1))) :
    simplexTimeMap (stdSimplex.const 1 (1 : Fin 2) (op m)) w = 1 := by
  apply Subtype.ext
  change (w.map (fun _ ↦ (1 : Fin 2))).weights 1 = 1
  rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
    Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
  simp only [↓reduceIte]
  have htot := w.total
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot

/-- Simplicial cylinder morphism `Δ[n] ⊗ Δ[1] ⟶ sliceMappingSpace p q` associated to a
continuous fiberwise homotopy `H : C((p.left × StdSimplex ℝ (Fin (n + 1))) × I, q.left)`. -/
@[expose] def cylOfHomotopy {Y : TopCat.{u}} {p q : Over Y} {n : ℕ}
    (H : C((p.left × StdSimplex ℝ (Fin (n + 1))) × I, q.left))
    (hH : ∀ z t, q.hom (H (z, t)) = p.hom z.1) :
    (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ sliceMappingSpace p q where
  app d := ↾fun ab ↦
    ⟨H.comp (((ContinuousMap.id p.left).prodMap
        ⟨_, StdSimplex.continuous_map ℝ (stdSimplex.objEquiv ab.1).toOrderHom⟩).prodMk
      ((simplexTimeMap ab.2).comp ContinuousMap.snd)),
      fun z ↦ hH _ _⟩
  naturality {d e} k := by
    rcases d with ⟨d⟩; rcases e with ⟨e⟩; rcases k with ⟨k⟩
    apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
    apply Subtype.ext; ext ⟨x, w⟩
    change H ((x, w.map ((stdSimplex.objEquiv α).toOrderHom ∘ k.toOrderHom)),
        simplexTimeMap ((Δ[1] : SSet.{u}).map k.op β) w) =
      H ((x, (w.map k.toOrderHom).map (stdSimplex.objEquiv α).toOrderHom),
        simplexTimeMap β (w.map k.toOrderHom))
    rw [StdSimplex.map_map, simplexTimeMap_map]
    rfl

private theorem cylOfHomotopy_ι₀ {Y : TopCat.{u}} {p q : Over Y} {n : ℕ}
    (H : C((p.left × StdSimplex ℝ (Fin (n + 1))) × I, q.left))
    (hH : ∀ z t, q.hom (H (z, t)) = p.hom z.1)
    (z : p.left × StdSimplex ℝ (Fin (n + 1))) :
    (SSet.yonedaEquiv (SSet.ι₀ ≫ cylOfHomotopy H hH)).1 z = H (z, 0) := by
  rcases z with ⟨x, w⟩
  change H ((x, w.map id), simplexTimeMap.{u} (stdSimplex.const.{u} 1 (0 : Fin 2) (op ⦋n⦌)) w) =
    H ((x, w), 0)
  rw [StdSimplex.map_id, simplexTimeMap_const_zero.{u}]

private theorem cylOfHomotopy_ι₁ {Y : TopCat.{u}} {p q : Over Y} {n : ℕ}
    (H : C((p.left × StdSimplex ℝ (Fin (n + 1))) × I, q.left))
    (hH : ∀ z t, q.hom (H (z, t)) = p.hom z.1)
    (z : p.left × StdSimplex ℝ (Fin (n + 1))) :
    (SSet.yonedaEquiv (SSet.ι₁ ≫ cylOfHomotopy H hH)).1 z = H (z, 1) := by
  rcases z with ⟨x, w⟩
  change H ((x, w.map id), simplexTimeMap.{u} (stdSimplex.const.{u} 1 (1 : Fin 2) (op ⦋n⦌)) w) =
    H ((x, w), 1)
  rw [StdSimplex.map_id, simplexTimeMap_const_one.{u}]

/-- Condition `(*)` from HTT Lemma 7.1.5.2 for an `n`-simplex of `sliceMappingSpace p |F|_Y`,
where `F = cellularPresheafOfSupport U hAnti`: there exists a locally finite open cover
`{O_v}` of `p.left × StdSimplex ℝ (Fin (n.len + 1))` with `tsupport (weight_v ∘ τ) ⊆ O_v` and
`⋂_{v ∈ V₀} O_v ⊆ (p.hom ∘ fst)⁻¹ (U V₀)` for every finite `V₀ ⊆ V`. -/
@[expose] def LocallyFiniteSupportCondition {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V]
    (U : Finset V → B) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (p : Over Y) {n : SimplexCategory}
    (τ : SliceMappingSimplex p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) n) :
    Prop :=
  ∃ O : V → Set (p.left × StdSimplex ℝ (Fin (n.len + 1))),
    (∀ v, IsOpen (O v)) ∧
    LocallyFinite O ∧
    (∀ v, tsupport (fun z ↦ (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 z)).weights v) ⊆ O v) ∧
    (∀ V₀ : Finset V, (⋂ v ∈ V₀, O v) ⊆
      (fun z : p.left × StdSimplex ℝ (Fin (n.len + 1)) ↦ p.hom z.1) ⁻¹' (U V₀).1)

private theorem locallyFinite_preimage_continuous {α β ι : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {f : α → β} (hf : Continuous f)
    {s : ι → Set β} (hs : LocallyFinite s) : LocallyFinite (fun i ↦ f ⁻¹' s i) := by
  intro a
  obtain ⟨U, hU, hfin⟩ := hs (f a)
  refine ⟨f ⁻¹' U, hf.continuousAt hU, hfin.subset fun i hi ↦ ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hi
  exact ⟨f x, hx1, hx2⟩

private theorem tsupport_comp_subset_preimage' {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Continuous f) (g : β → ℝ) :
    tsupport (g ∘ f) ⊆ f ⁻¹' tsupport g := by
  have h1 : Function.support (g ∘ f) ⊆ f ⁻¹' Function.support g := fun _ h ↦ h
  exact (closure_mono h1).trans (hf.closure_preimage_subset (Function.support g))

/-- The simplicial subset `Map^0_{Top/Y}(p, |F|_Y) ⊆ sliceMappingSpace p |F|_Y` defined in
HTT Lemma 7.1.5.2 by `LocallyFiniteSupportCondition`. -/
@[expose] def locallyFiniteSliceMappingSpace {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V]
    (U : Finset V → B) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (p : Over Y) :
    (sliceMappingSpace p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex where
  obj n := Set.ofPred fun τ ↦ LocallyFiniteSupportCondition U hAnti p τ
  map {n m} k τ hτ := by
    obtain ⟨O, hOopen, hOlf, hOsupp, hOinter⟩ := hτ
    let φ : C(p.left × StdSimplex ℝ (Fin (m.unop.len + 1)),
        p.left × StdSimplex ℝ (Fin (n.unop.len + 1))) :=
      (ContinuousMap.id p.left).prodMap ⟨_, StdSimplex.continuous_map ℝ k.unop⟩
    refine ⟨fun v ↦ φ ⁻¹' O v,
      fun v ↦ (hOopen v).preimage φ.continuous,
      locallyFinite_preimage_continuous φ.continuous hOlf,
      fun v ↦ (tsupport_comp_subset_preimage' φ.continuous
        (fun z ↦ (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 z)).weights v)).trans
        (Set.preimage_mono (hOsupp v)),
      fun V₀ z hz ↦ ?_⟩
    have hmem : φ z ∈ ⋂ v ∈ V₀, O v := by
      rw [Set.mem_iInter₂] at hz ⊢
      exact fun v hv ↦ hz v hv
    exact hOinter V₀ hmem

@[simp] theorem mem_locallyFiniteSliceMappingSpace_iff {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V]
    (U : Finset V → B) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (p : Over Y) {n : SimplexCategory}
    (τ : SliceMappingSimplex p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) n) :
    τ ∈ (locallyFiniteSliceMappingSpace U hAnti p).obj (op n) ↔
      LocallyFiniteSupportCondition U hAnti p τ :=
  Iff.rfl

/-- For support data as in HTT Corollary 7.1.5.5, the presheaf used here is
`OrderedSupportData.presheaf`. -/
theorem cellularPresheafOfSupport_orderedSupportData {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V] (D : OrderedSupportData B V) :
    cellularPresheafOfSupport D.supportOpen (fun h ↦ D.supportOpen_antitone h) = D.presheaf :=
  rfl

/-- The barycentric weights used here are those of `OrderedSupportData`. -/
theorem relWeights_orderedSupportData {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V] (D : OrderedSupportData B V) (z : D.Space) :
    relWeights (cellularPresheafOfSupport_ι D.supportOpen fun h ↦ D.supportOpen_antitone h) z =
      D.weights z := by
  obtain ⟨⟨⟨W, n, a⟩, x, s⟩, rfl⟩ := Quot.exists_rep z
  exact (relWeights_ι _ W n a x s).trans (D.weights_ι W n a (x, s)).symm

/-- The two descriptions of `Map^0_{Top/Y}(p, |F|_Y)` agree: `locallyFiniteSliceMappingSpace`
and `locallyFiniteMapSubcomplex`. -/
theorem locallyFiniteSliceMappingSpace_orderedSupportData {Y : TopCat.{u}} {B : Set (Opens Y)}
    {V : Type u} [LinearOrder V] (D : OrderedSupportData B V) (p : Over Y) :
    locallyFiniteSliceMappingSpace D.supportOpen (fun h ↦ D.supportOpen_antitone h) p =
      locallyFiniteMapSubcomplex D p := by
  ext n τ
  change (∃ O : V → Set _, _) ↔ ∃ O : V → Set _, _
  refine exists_congr fun O ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall_congr' fun v ↦ ?_
  have h : (fun z ↦ (relWeights (cellularPresheafOfSupport_ι D.supportOpen fun h ↦
      D.supportOpen_antitone h) (τ.1 z)).weights v) = fun z ↦ (D.weights (τ.1 z)).weights v :=
    funext fun z ↦ congrArg (fun w : StdSimplex ℝ V ↦ w.weights v)
      (relWeights_orderedSupportData D (τ.1 z))
  exact iff_of_eq (congrArg (fun f ↦ tsupport f ⊆ O v) h)

/-- **Formal disproof of the Kan-complex assertion in HTT Lemma 7.1.5.2 (`Hub #3548`)**:
Even over `Y = *` with `p = 𝟙 *`, `V = Fin 3`, and `U(∅) = *` (taking `U(V₀) = ∅` if
`{0, 2} ⊆ V₀` and `U(V₀) = *` otherwise, so `F(*) ≅ Λ[2, 1]`), the simplicial subset
`locallyFiniteSliceMappingSpace U hAnti p` (`Map^0`) fails to be a Kan complex: the canonical
`Λ[2, 1]`-horn formed by the edges `[0, 1]` and `[1, 2]` admits no `2`-simplex filler in
`Map^0`, because on any extension to `|Δ[2]|`, vertex `1` lies in both `tsupport(φ₀)` and
`tsupport(φ₂)`, forcing `O₀ ∩ O₂ ≠ ∅` in contradiction to `O₀ ∩ O₂ ⊆ π⁻¹(U({0, 2})) = ∅`. -/
theorem not_kanComplex_locallyFiniteSliceMappingSpace :
    ∃ (Y : TopCat.{u}) (_ : T2Space Y) (_ : ParacompactSpace Y)
      (p : Over Y) (_ : T2Space p.left) (_ : ParacompactSpace p.left)
      (V : Type u) (_ : LinearOrder V)
      (U : Finset V → paracompactOpens Y)
      (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀),
      U ∅ = ⟨⊤, univ_mem_paracompactOpenBasis⟩ ∧
      ¬ (locallyFiniteSliceMappingSpace U hAnti p : SSet.{u}).KanComplex := by
  let Y : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let p : Over Y := Over.mk (𝟙 Y)
  let V : Type u := ULift.{u} (Fin 3)
  let instLO : LinearOrder V := LinearOrder.lift' ULift.down ULift.down_injective
  let v0 : V := ULift.up (0 : Fin 3)
  let v1 : V := ULift.up (1 : Fin 3)
  let v2 : V := ULift.up (2 : Fin 3)
  let topB : paracompactOpens Y := ⟨⊤, univ_mem_paracompactOpenBasis⟩
  let botB : paracompactOpens Y := ⟨⊥, empty_mem_paracompactOpenBasis⟩
  let U : Finset V → paracompactOpens Y := fun V₀ ↦ if v0 ∈ V₀ ∧ v2 ∈ V₀ then botB else topB
  have hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀ := by
    intro V₀ V₁ hsub
    dsimp only [U]
    by_cases h1 : v0 ∈ V₁ ∧ v2 ∈ V₁ <;> by_cases h0 : v0 ∈ V₀ ∧ v2 ∈ V₀
    · simp only [h1, h0, le_rfl]
    · simp only [h1, h0, ↓reduceIte]; exact show (⊥ : Opens Y) ≤ ⊤ from bot_le
    · exfalso; exact h1 ⟨hsub h0.1, hsub h0.2⟩
    · simp only [h1, h0, ↓reduceIte, le_rfl]
  refine ⟨Y, inferInstance, inferInstance, p,
    inferInstanceAs (T2Space PUnit.{u + 1}), inferInstanceAs (ParacompactSpace PUnit.{u + 1}),
    V, instLO, U, hAnti, by simp [U, topB], ?_⟩
  intro hKan
  let F := cellularPresheafOfSupport U hAnti
  let ι := cellularPresheafOfSupport_ι U hAnti
  let M0 := locallyFiniteSliceMappingSpace U hAnti p
  -- Construct a horn `Λ[2, 1] ⟶ M0` sending every simplex of `Λ[2, 1]` into the matching
  -- cell of `|F|_Y` over `topB`.
  have hHornMiss : ∀ {d : ℕ} (α : (Δ[2] : SSet.{u}) _⦋d⦌),
      α ∈ Λ[2, 1].obj (op ⦋d⦌) → (∀ j, α j ≠ 0) ∨ (∀ j, α j ≠ 2) := by
    intro d α hα
    rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hα
    obtain ⟨⟨k, hk⟩, hface⟩ := hα
    rw [stdSimplex.mem_face_iff] at hface
    have hk' : k ≠ 1 := hk
    fin_cases k
    · left; intro j h0
      have := hface j; rw [Finset.mem_compl, Finset.mem_singleton] at this; exact this h0
    · exact absurd rfl hk'
    · right; intro j h2
      have := hface j; rw [Finset.mem_compl, Finset.mem_singleton] at this; exact this h2
  let hornSimplex {m : SimplexCategory} (α : (Λ[2, 1] : SSet.{u}).obj (op m)) :
      (F.obj (op topB)).obj (op m) :=
    ⟨(orderedSimplexEquiv m).symm
        ⟨fun j ↦ ULift.up ((stdSimplex.objEquiv α.1).toOrderHom j),
          fun _ _ h ↦ (stdSimplex.objEquiv α.1).toOrderHom.monotone h⟩, by
      change topB ≤ U (orderedSimplexVertices _)
      dsimp only [U]
      have hNotBoth : ¬ (v0 ∈ orderedSimplexVertices
            ((orderedSimplexEquiv m).symm
              ⟨fun j ↦ ULift.up ((stdSimplex.objEquiv α.1).toOrderHom j),
                fun _ _ h ↦ (stdSimplex.objEquiv α.1).toOrderHom.monotone h⟩) ∧
          v2 ∈ orderedSimplexVertices
            ((orderedSimplexEquiv m).symm
              ⟨fun j ↦ ULift.up ((stdSimplex.objEquiv α.1).toOrderHom j),
                fun _ _ h ↦ (stdSimplex.objEquiv α.1).toOrderHom.monotone h⟩)) := by
        rintro ⟨h0, h2⟩
        simp only [orderedSimplexVertices, Finset.mem_image, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply] at h0 h2
        obtain ⟨j0, hj0⟩ := h0
        obtain ⟨j2, hj2⟩ := h2
        rcases hHornMiss α.1 α.2 with hNo0 | hNo2
        · exact hNo0 j0 (congrArg ULift.down hj0)
        · exact hNo2 j2 (congrArg ULift.down hj2)
      simp only [hNotBoth, ↓reduceIte, le_rfl]⟩
  have hHornCellVerts : ∀ {m : SimplexCategory} (α : (Λ[2, 1] : SSet.{u}).obj (op m))
      (j : Fin (m.len + 1)),
      cellVertices ι (hornSimplex α) j = ULift.up ((stdSimplex.objEquiv α.1).toOrderHom j) :=
    fun _ _ ↦ rfl
  let hornMap : (Λ[2, 1] : SSet.{u}) ⟶ (M0 : SSet.{u}) :=
    { app d := ↾fun α ↦
        ⟨⟨⟨fun z ↦ RelativeRealization.ι F topB d.unop (hornSimplex α) (⟨PUnit.unit, trivial⟩, z.2),
            (RelativeRealization.ι F topB d.unop (hornSimplex α)).continuous.comp
              (continuous_const.prodMk continuous_snd)⟩,
          fun _ ↦ rfl⟩, by
          -- Witness `LocallyFiniteSupportCondition` using `O v := ∅` on the missing vertex `0` or `2`.
          have : Finite V := Finite.of_equiv (Fin 3) Equiv.ulift.symm
          rcases hHornMiss α.1 α.2 with hNo0 | hNo2
          · refine ⟨fun v ↦ if v = v0 then ∅ else Set.univ,
              fun v ↦ by dsimp only; split_ifs <;> [exact isOpen_empty; exact isOpen_univ],
              locallyFinite_of_finite _,
              fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
            · dsimp only
              split_ifs with hv
              · subst hv
                refine closure_minimal (fun z hz ↦ ?_) isClosed_empty
                apply hz
                change ((z.2.map (cellVertices ι (hornSimplex α))).weights v0) = 0
                rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
                  Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
                apply Finset.sum_eq_zero; intro j _
                have hne : cellVertices ι (hornSimplex α) j ≠ v0 := fun h ↦
                  hNo0 j (congrArg ULift.down ((hHornCellVerts α j).symm.trans h))
                simp [hne]
              · exact Set.subset_univ _
            · dsimp only [U]
              split_ifs with h02
              · have := Set.mem_iInter₂.1 hz v0 h02.1
                simp only [↓reduceIte, Set.mem_empty_iff_false] at this
              · trivial
          · refine ⟨fun v ↦ if v = v2 then ∅ else Set.univ,
              fun v ↦ by dsimp only; split_ifs <;> [exact isOpen_empty; exact isOpen_univ],
              locallyFinite_of_finite _,
              fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
            · dsimp only
              split_ifs with hv
              · subst hv
                refine closure_minimal (fun z hz ↦ ?_) isClosed_empty
                apply hz
                change ((z.2.map (cellVertices ι (hornSimplex α))).weights v2) = 0
                rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
                  Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
                apply Finset.sum_eq_zero; intro j _
                have hne : cellVertices ι (hornSimplex α) j ≠ v2 := fun h ↦
                  hNo2 j (congrArg ULift.down ((hHornCellVerts α j).symm.trans h))
                simp [hne]
              · exact Set.subset_univ _
            · dsimp only [U]
              split_ifs with h02
              · have := Set.mem_iInter₂.1 hz v2 h02.2
                simp only [↓reduceIte, Set.mem_empty_iff_false] at this
              · trivial⟩
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro α
        apply Subtype.ext; apply Subtype.ext; ext ⟨_, w⟩
        change RelativeRealization.ι F topB e.unop (hornSimplex ((Λ[2, 1] : SSet.{u}).map k α))
            (⟨PUnit.unit, trivial⟩, w) =
          RelativeRealization.ι F topB d.unop (hornSimplex α)
            (⟨PUnit.unit, trivial⟩, w.map k.unop.toOrderHom)
        have hSimp : (F.obj (op topB)).map k (hornSimplex α) =
            hornSimplex ((Λ[2, 1] : SSet.{u}).map k α) := by
          apply Subtype.ext; apply (orderedSimplexEquiv e.unop).injective; ext j; rfl
        rw [← hSimp]
        exact RelativeRealization.ι_simplex F topB k.unop (hornSimplex α) ⟨PUnit.unit, trivial⟩ w }
  -- Since `M0` is assumed to be a Kan complex, `hornMap` fills to a `2`-simplex `fill : Δ[2] ⟶ M0`.
  have hLift : HasLiftingProperty Λ[2, 1].ι (terminal.from (M0 : SSet.{u})) := by
    have hFib : Fibration (terminal.from (M0 : SSet.{u})) :=
      (isFibrant_iff (M0 : SSet.{u})).1 hKan
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 hFib _
      (SSet.modelCategoryQuillen.horn_ι_mem_J 2 1)
  have hSq : CommSq hornMap Λ[2, 1].ι (terminal.from (M0 : SSet.{u})) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨fill, hfill, _⟩ := hLift.sq_hasLift hSq
  let τ : SliceMappingSimplex p (RelativeRealization.obj F) ⦋2⦌ :=
    (M0.ι.app (op ⦋2⦌)) (SSet.yonedaEquiv fill)
  have hτCond : LocallyFiniteSupportCondition U hAnti p τ := (SSet.yonedaEquiv fill).2
  obtain ⟨O, hOopen, _, hOsupp, hOinter⟩ := hτCond
  -- Evaluate `fill` on the two edges `δ 2` (`[0, 1]`) and `δ 0` (`[1, 2]`) of `Λ[2, 1]`.
  let e01 : (Λ[2, 1] : SSet.{u}) _⦋1⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)), by
      rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨⟨2, by decide⟩, ?_⟩
      rw [stdSimplex.mem_face_iff]; intro j
      rw [Finset.mem_compl, Finset.mem_singleton]
      fin_cases j <;> decide⟩
  let e12 : (Λ[2, 1] : SSet.{u}) _⦋1⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)), by
      rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨⟨0, by decide⟩, ?_⟩
      rw [stdSimplex.mem_face_iff]; intro j
      rw [Finset.mem_compl, Finset.mem_singleton]
      fin_cases j <;> decide⟩
  have hFaceEq : ∀ (e : (Λ[2, 1] : SSet.{u}) _⦋1⦌) (w : StdSimplex ℝ (Fin 2)),
      τ.1 (PUnit.unit, w.map (stdSimplex.objEquiv e.1).toOrderHom) =
        RelativeRealization.ι F topB ⦋1⦌ (hornSimplex e) (⟨PUnit.unit, trivial⟩, w) := by
    intro e w
    have hApp : (M0.ι.app (op ⦋1⦌)) ((Λ[2, 1].ι ≫ fill).app (op ⦋1⦌) e) =
        (M0.ι.app (op ⦋1⦌)) (hornMap.app (op ⦋1⦌) e) := by rw [hfill]
    have hVal := congrArg (fun s : SliceMappingSimplex p (RelativeRealization.obj F) ⦋1⦌ ↦
      s.1 (PUnit.unit, w)) hApp
    have hLhs : ((M0.ι.app (op ⦋1⦌)) ((Λ[2, 1].ι ≫ fill).app (op ⦋1⦌) e)).1 (PUnit.unit, w) =
        τ.1 (PUnit.unit, w.map (stdSimplex.objEquiv e.1).toOrderHom) := by
      have hNat := (fill ≫ M0.ι).naturality_apply (stdSimplex.objEquiv e.1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      have hArg : (Δ[2] : SSet.{u}).map (stdSimplex.objEquiv e.1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = e.1 := by
        apply stdSimplex.objEquiv.injective
        change stdSimplex.objEquiv e.1 ≫ 𝟙 ⦋2⦌ = stdSimplex.objEquiv e.1
        exact Category.comp_id _
      rw [hArg] at hNat
      exact congrArg (fun s : SliceMappingSimplex p (RelativeRealization.obj F) ⦋1⦌ ↦
        s.1 (PUnit.unit, w)) hNat
    exact hLhs.symm.trans hVal
  -- Show that vertex `z1 = ((), vertex 1)` lies in both `O v0` and `O v2`.
  let vtx1 : StdSimplex ℝ (Fin 3) :=
    ⟨Finsupp.single (1 : Fin 3) 1, fun i ↦ by by_cases h : i = 1 <;> simp [h], by simp⟩
  let z1 : p.left × StdSimplex ℝ (Fin 3) := (PUnit.unit, vtx1)
  have hz1_O0 : z1 ∈ O v0 := by
    apply hOsupp v0
    rw [tsupport, mem_closure_iff_nhds]
    intro U_nhds hU_nhds
    -- Pull back `U_nhds` along `t ↦ ((), (1 - t) e₁ + t e₀)` on `[0, 1]`.
    let path0 : C(I, p.left × StdSimplex ℝ (Fin 3)) :=
      (ContinuousMap.const _ PUnit.unit).prodMk
        ⟨fun t ↦ (⟨Finsupp.equivFunOnFinite.symm ![((t : ℝ)), 1 - (t : ℝ)],
            fun i ↦ by fin_cases i <;> [exact t.2.1; exact sub_nonneg.2 t.2.2],
            by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp⟩ :
              StdSimplex ℝ (Fin 2)).map (stdSimplex.objEquiv e01.1).toOrderHom,
          (StdSimplex.continuous_map ℝ _).comp (by
            rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
            exact continuous_pi fun i ↦ by
              fin_cases i
              · exact continuous_subtype_val
              · exact continuous_const.sub continuous_subtype_val)⟩
    have hpath0_0 : path0 0 = z1 := by
      apply Prod.ext
      · rfl
      · apply StdSimplex.weights_inj.1; ext i
        change (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)).toOrderHom _).weights i =
          vtx1.weights i
        rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
          Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]), Fin.sum_univ_two]
        fin_cases i <;> simp [vtx1, SimplexCategory.δ, Fin.succAbove]
    have hPre : path0 ⁻¹' U_nhds ∈ nhds (0 : I) := by
      have hCont := path0.continuous.continuousAt (x := (0 : I))
      rw [ContinuousAt, hpath0_0] at hCont
      exact hCont hU_nhds
    rw [Metric.mem_nhds_iff] at hPre
    obtain ⟨δ, hδpos, hδsub⟩ := hPre
    let t₀ : I := ⟨min (δ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have ht₀pos : (0 : ℝ) < (t₀ : ℝ) := lt_min (by linarith) zero_lt_one
    have ht₀mem : path0 t₀ ∈ U_nhds := hδsub (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change abs ((t₀ : ℝ) - 0) < δ
      rw [sub_zero, abs_of_pos ht₀pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨path0 t₀, ht₀mem, ?_⟩
    change (relWeights ι (τ.1 (path0 t₀))).weights v0 ≠ 0
    rw [show τ.1 (path0 t₀) = RelativeRealization.ι F topB ⦋1⦌ (hornSimplex e01)
      (⟨PUnit.unit, trivial⟩, _) from hFaceEq e01 _, relWeights_ι,
      StdSimplex.weights_map, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]), Fin.sum_univ_two]
    have hc0 : cellVertices ι (hornSimplex e01) 0 = v0 := rfl
    have hc1 : cellVertices ι (hornSimplex e01) 1 ≠ v0 := by
      change ULift.up (1 : Fin 3) ≠ ULift.up (0 : Fin 3); decide
    simp only [hc0, hc1, ↓reduceIte, add_zero]
    exact ne_of_gt ht₀pos
  have hz1_O2 : z1 ∈ O v2 := by
    apply hOsupp v2
    rw [tsupport, mem_closure_iff_nhds]
    intro U_nhds hU_nhds
    let path2 : C(I, p.left × StdSimplex ℝ (Fin 3)) :=
      (ContinuousMap.const _ PUnit.unit).prodMk
        ⟨fun t ↦ (⟨Finsupp.equivFunOnFinite.symm ![1 - (t : ℝ), ((t : ℝ))],
            fun i ↦ by fin_cases i <;> [exact sub_nonneg.2 t.2.2; exact t.2.1],
            by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp⟩ :
              StdSimplex ℝ (Fin 2)).map (stdSimplex.objEquiv e12.1).toOrderHom,
          (StdSimplex.continuous_map ℝ _).comp (by
            rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
            exact continuous_pi fun i ↦ by
              fin_cases i
              · exact continuous_const.sub continuous_subtype_val
              · exact continuous_subtype_val)⟩
    have hpath2_0 : path2 0 = z1 := by
      apply Prod.ext
      · rfl
      · apply StdSimplex.weights_inj.1; ext i
        change (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)).toOrderHom _).weights i =
          vtx1.weights i
        rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
          Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]), Fin.sum_univ_two]
        fin_cases i <;> simp [vtx1, SimplexCategory.δ, Fin.succAbove]
    have hPre : path2 ⁻¹' U_nhds ∈ nhds (0 : I) := by
      have hCont := path2.continuous.continuousAt (x := (0 : I))
      rw [ContinuousAt, hpath2_0] at hCont
      exact hCont hU_nhds
    rw [Metric.mem_nhds_iff] at hPre
    obtain ⟨δ, hδpos, hδsub⟩ := hPre
    let t₀ : I := ⟨min (δ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have ht₀pos : (0 : ℝ) < (t₀ : ℝ) := lt_min (by linarith) zero_lt_one
    have ht₀mem : path2 t₀ ∈ U_nhds := hδsub (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change abs ((t₀ : ℝ) - 0) < δ
      rw [sub_zero, abs_of_pos ht₀pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨path2 t₀, ht₀mem, ?_⟩
    change (relWeights ι (τ.1 (path2 t₀))).weights v2 ≠ 0
    rw [show τ.1 (path2 t₀) = RelativeRealization.ι F topB ⦋1⦌ (hornSimplex e12)
      (⟨PUnit.unit, trivial⟩, _) from hFaceEq e12 _, relWeights_ι,
      StdSimplex.weights_map, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]), Fin.sum_univ_two]
    have hc0 : cellVertices ι (hornSimplex e12) 0 ≠ v2 := by
      change ULift.up (1 : Fin 3) ≠ ULift.up (2 : Fin 3); decide
    have hc1 : cellVertices ι (hornSimplex e12) 1 = v2 := rfl
    simp only [hc0, hc1, ↓reduceIte, zero_add]
    exact ne_of_gt ht₀pos
  have hz1_inter : z1 ∈ ⋂ v ∈ ({v0, v2} : Finset V), O v := by
    rw [Set.mem_iInter₂]; intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv2
    · exact hz1_O0
    · rw [Finset.mem_singleton.1 hv2]; exact hz1_O2
  have hBotMem := hOinter {v0, v2} hz1_inter
  have hU02 : U {v0, v2} = botB := by
    dsimp only [U]
    have : v0 ∈ ({v0, v2} : Finset V) ∧ v2 ∈ ({v0, v2} : Finset V) := by simp
    simp [this]
  rw [hU02] at hBotMem
  exact hBotMem

/-- The piecewise-linear time reparametrization `t ↦ min (2 * t) 1` used in HTT Lemma 7.1.5.2
and HTT Remark 7.1.5.3. -/
@[expose] def piecewiseTime : C(I, I) where
  toFun t := ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).min continuous_const) _

@[simp] theorem piecewiseTime_zero : piecewiseTime 0 = 0 := by
  apply Subtype.ext; change min (2 * (0 : ℝ)) 1 = 0; norm_num

@[simp] theorem piecewiseTime_one : piecewiseTime 1 = 1 := by
  apply Subtype.ext; change min (2 * (1 : ℝ)) 1 = 1; norm_num

private theorem boundaryWhiskerRight_app {n : ℕ} (d : SimplexCategoryᵒᵖ)
    (ab : ((∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj d) :
    (∂Δ[n].ι ▷ (Δ[1] : SSet.{u})).app d ab = (ab.1.1, ab.2) := by
  apply Prod.ext
  · have h := NatTrans.congr_app
      (CartesianMonoidalCategory.whiskerRight_fst ∂Δ[n].ι (Δ[1] : SSet.{u})) d
    exact ConcreteCategory.congr_hom h ab
  · have h := NatTrans.congr_app
      (CartesianMonoidalCategory.whiskerRight_snd ∂Δ[n].ι (Δ[1] : SSet.{u})) d
    exact ConcreteCategory.congr_hom h ab

/-- **HTT Remark 7.1.5.3 (second inclusion / corrected working HTT Lemma 7.1.5.2)**:
Let `F = cellularPresheafOfSupport U hAnti` on a basis `B` closed under binary intersections,
and let `p : Over Y` have paracompact Hausdorff domain `p.left`. Suppose `M1` is a Kan
subcomplex of `sliceMappingSpace p |F|_Y` that contains `Map^0 = locallyFiniteSliceMappingSpace`
and is closed under locally-finite straight-line homotopies (for any reparametrization
`α : C(I, I)` with `α 0 = 0` and `α 1 = 1`, e.g. `piecewiseTime` or `ContinuousMap.id I`).
Then the inclusion `M1.ι : M1 ↪ sliceMappingSpace p |F|_Y` is a weak homotopy equivalence
of Kan complexes. -/
theorem simplicialGeometricWeakEquivalences_of_straightLineClosed
    {Y : TopCat.{u}} {B : Set (Opens Y)}
    (hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B)
    {V : Type u} [LinearOrder V]
    (U : Finset V → B) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (hTop : (U ∅).1 = ⊤)
    (p : Over Y) [T2Space p.left] [ParacompactSpace p.left]
    (M1 : (sliceMappingSpace p
      (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).Subcomplex)
    [(M1 : SSet.{u}).KanComplex]
    (hMap0 : locallyFiniteSliceMappingSpace U hAnti p ≤ M1)
    (α : C(I, I)) (hα0 : α 0 = 0) (hα1 : α 1 = 1)
    (hStraight : ∀ (m : ℕ)
      (a : SliceMappingSimplex p
        (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) ⦋m⦌)
      (_ha : a ∈ M1.obj (op ⦋m⦌))
      (O' : V → Set (p.left × StdSimplex ℝ (Fin (m + 1))))
      (_hO'open : ∀ v, IsOpen (O' v))
      (_hO'lf : LocallyFinite O')
      (g' : V → C(p.left × StdSimplex ℝ (Fin (m + 1)), ℝ))
      (_hg'nonneg : ∀ v z, 0 ≤ g' v z)
      (_hg'supp : ∀ v, tsupport (g' v) ⊆ O' v)
      (_hg'sum : ∀ z, ∑' v, g' v z = 1)
      (_hO'pos : ∀ v, ∀ z ∈ O' v,
        0 < (relWeights (cellularPresheafOfSupport_ι U hAnti) (a.1 z)).weights v)
      (H : C((p.left × StdSimplex ℝ (Fin (m + 1))) × I,
        (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).left))
      (hHbase : ∀ z t,
        (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)).hom (H (z, t)) = p.hom z.1)
      (_hHweights : ∀ z t v,
        (relWeights (cellularPresheafOfSupport_ι U hAnti) (H (z, t))).weights v =
          (1 - (α t : ℝ)) * (relWeights (cellularPresheafOfSupport_ι U hAnti) (a.1 z)).weights v +
            (α t : ℝ) * g' v z),
      ∃ G₁ : (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (M1 : SSet.{u}),
        G₁ ≫ M1.ι = cylOfHomotopy H hHbase) :
    simplicialGeometricWeakEquivalences M1.ι := by
  let F := cellularPresheafOfSupport U hAnti
  let ι := cellularPresheafOfSupport_ι U hAnti
  have : Mono ι := mono_cellularPresheafOfSupport_ι U hAnti
  have : (sliceMappingSpace p (RelativeRealization.obj F)).KanComplex :=
    sliceMappingSpace_kanComplex p (RelativeRealization.obj F)
  apply simplicialGeometricWeakEquivalences_of_cylinder_lifting M1.ι
  intro n f g hfg
  let g₀ : SliceMappingSimplex p (RelativeRealization.obj F) ⦋n⦌ := SSet.yonedaEquiv g
  let Z := p.left × StdSimplex ℝ (Fin (n + 1))
  let g₀Map : C(Z, RelativeRealization.Space F) := g₀.1
  have : CompactSpace (StdSimplex ℝ (Fin (n + 1))) := StdSimplex.compactSpace ℝ (Fin (n + 1))
  have : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  -- Open cover of `Z` by positivity sets of the barycentric weights of `g₀`.
  let O_pos : V → Set Z := fun v ↦
    (fun z : Z ↦ (relWeights ι (g₀Map z)).weights v) ⁻¹' Set.Ioi 0
  have hOposOpen : ∀ v, IsOpen (O_pos v) := fun v ↦
    isOpen_Ioi.preimage ((continuous_relWeight ι v).comp g₀Map.continuous)
  have hOposCov : (⋃ v : V, O_pos v) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_contra hAll
    push Not at hAll
    have hZero : ∀ v, (relWeights ι (g₀Map z)).weights v = 0 := fun v ↦
      le_antisymm (not_lt.1 (hAll v)) ((relWeights ι (g₀Map z)).nonneg v)
    have htot := (relWeights ι (g₀Map z)).total
    rw [Finsupp.sum] at htot
    have hSum0 : ∑ v ∈ (relWeights ι (g₀Map z)).weights.support,
        (relWeights ι (g₀Map z)).weights v = 0 :=
      Finset.sum_eq_zero fun v _ ↦ hZero v
    linarith
  obtain ⟨O', hO'open, hO'cov, hO'lf, hO'sub⟩ := precise_refinement O_pos hOposOpen hOposCov
  obtain ⟨ρ, hρsub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ O' hO'open hO'lf (by rw [hO'cov])
  let g' : V → C(Z, ℝ) := fun v ↦ ρ v
  have hg'nonneg : ∀ v z, 0 ≤ g' v z := fun v z ↦ ρ.nonneg v z
  have hg'supp : ∀ v, tsupport (g' v) ⊆ O' v := fun v ↦ hρsub v
  have hg'sum : ∀ z, ∑' v, g' v z = 1 := fun z ↦
    (tsum_eq_sum (s := ρ.finsupport z) fun v hv ↦ by
      by_contra hne
      exact hv ((ρ.mem_finsupport z).2 hne)).trans (ρ.sum_finsupport (Set.mem_univ z))
  have hO'pos : ∀ v, ∀ z ∈ O' v, 0 < (relWeights ι (g₀Map z)).weights v :=
    fun v z hz ↦ hO'sub v hz
  -- Build the continuous straight-line homotopy `H : C(Z × I, |F|_Y)`.
  obtain ⟨H, hHbase0, hHweights⟩ :=
    exists_locallyFinite_straightHomotopy ι hInter2 g₀Map O' hO'open hO'lf g' hg'nonneg hg'supp
      hg'sum hO'pos α
  have hHbase : ∀ (z : Z) (t : I), (RelativeRealization.obj F).hom (H (z, t)) = p.hom z.1 :=
    fun z t ↦ (hHbase0 z t).trans (g₀.2 z)
  let G : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
      sliceMappingSpace p (RelativeRealization.obj F) :=
    cylOfHomotopy H hHbase
  -- Check `t = 0`: `SSet.ι₀ ≫ G = g`.
  have hG₀ : SSet.ι₀ ≫ G = g := by
    apply SSet.yonedaEquiv.injective
    apply Subtype.ext; ext z
    refine (cylOfHomotopy_ι₀ (q := RelativeRealization.obj F) (n := n) H hHbase z).trans ?_
    apply relSpace_ext ι hInter2
    · exact (hHbase z 0).trans (g₀.2 z).symm
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights ι (H (z, 0))).weights v = (relWeights ι (g₀Map z)).weights v
      rw [hHweights z 0 v, hα0]
      simp
  -- Check `t = 1`: `H(·, 1)` lies in `Map^0 ≤ M1`.
  let topSimplex : SliceMappingSimplex p (RelativeRealization.obj F) ⦋n⦌ :=
    ⟨⟨fun z ↦ H (z, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      fun z ↦ hHbase z 1⟩
  have hTopMem0 : topSimplex ∈ (locallyFiniteSliceMappingSpace U hAnti p).obj (op ⦋n⦌) := by
    refine ⟨O', hO'open, hO'lf, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
    · have hEqFun : (fun z : Z ↦ (relWeights ι (topSimplex.1 z)).weights v) = g' v := by
        funext z
        change (relWeights ι (H (z, 1))).weights v = g' v z
        rw [hHweights z 1 v, hα1]
        simp
      rw [hEqFun]
      exact hg'supp v
    · rcases V₀.eq_empty_or_nonempty with rfl | hne
      · change p.hom z.1 ∈ (U ∅).1
        rw [hTop]
        trivial
      · have hAllPos : ∀ v ∈ V₀, 0 < (relWeights ι (g₀Map z)).weights v :=
          fun v hv ↦ hO'pos v z (Set.mem_iInter₂.1 hz v hv)
        have hMem := base_mem_support_of_pos_weights ι
          (cellularPresheafOfSupport_hasSupport U hAnti V₀ hne) (g₀Map z) hAllPos
        change p.hom z.1 ∈ (U V₀).1
        rwa [← g₀.2 z]
  have hTopMem1 : topSimplex ∈ M1.obj (op ⦋n⦌) := hMap0 (op ⦋n⦌) hTopMem0
  let H_top : (Δ[n] : SSet.{u}) ⟶ (M1 : SSet.{u}) := SSet.yonedaEquiv.symm ⟨topSimplex, hTopMem1⟩
  have hG₁ : SSet.ι₁ ≫ G = H_top ≫ M1.ι := by
    apply SSet.yonedaEquiv.injective
    apply Subtype.ext; ext z
    refine (cylOfHomotopy_ι₁ (q := RelativeRealization.obj F) (n := n) H hHbase z).trans ?_
    change H (z, 1) = (SSet.yonedaEquiv (H_top ≫ M1.ι)).1 z
    rw [SSet.yonedaEquiv_comp]
    change topSimplex.1 z = ((M1.ι.app (op ⦋n⦌)) (SSet.yonedaEquiv H_top)).1 z
    rw [Equiv.apply_symm_apply]
    rfl
  -- Check the side `∂Δ[n].ι ▷ Δ[1] ≫ G` factors through `M1` by `hStraight`.
  have hSideMem : ∀ (d : SimplexCategoryᵒᵖ) (ab : ((∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj d),
      G.app d (ab.1.1, ab.2) ∈ M1.obj d := by
    rintro ⟨⟨k⟩⟩ ⟨α_bdry, β⟩
    let φ_α : C(p.left × StdSimplex ℝ (Fin (k + 1)), Z) :=
      (ContinuousMap.id p.left).prodMap
        ⟨_, StdSimplex.continuous_map ℝ (stdSimplex.objEquiv α_bdry.1).toOrderHom⟩
    let a : SliceMappingSimplex p (RelativeRealization.obj F) ⦋k⦌ :=
      (M1.ι.app (op ⦋k⦌)) (f.app (op ⦋k⦌) α_bdry)
    have haMem : a ∈ M1.obj (op ⦋k⦌) := (f.app (op ⦋k⦌) α_bdry).2
    have haVal : ∀ z, a.1 z = g₀Map (φ_α z) := by
      intro z
      have h1 : a = ((∂Δ[n].ι ≫ g).app (op ⦋k⦌)) α_bdry := by
        change ((f ≫ M1.ι).app (op ⦋k⦌)) α_bdry = _
        rw [hfg]
      rw [h1]
      have hNat := g.naturality_apply (stdSimplex.objEquiv α_bdry.1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
      have hArg : (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv α_bdry.1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = α_bdry.1 := by
        apply stdSimplex.objEquiv.injective
        change stdSimplex.objEquiv α_bdry.1 ≫ 𝟙 ⦋n⦌ = stdSimplex.objEquiv α_bdry.1
        exact Category.comp_id _
      rw [hArg] at hNat
      exact congrArg (fun s : (sliceMappingSpace p (RelativeRealization.obj F)) _⦋k⦌ ↦
        (s : SliceMappingSimplex p (RelativeRealization.obj F) ⦋k⦌).1 z) hNat
    let H_α : C((p.left × StdSimplex ℝ (Fin (k + 1))) × I, (RelativeRealization.obj F).left) :=
      H.comp (φ_α.prodMap (ContinuousMap.id I))
    have hHαbase : ∀ z t, (RelativeRealization.obj F).hom (H_α (z, t)) = p.hom z.1 :=
      fun z t ↦ hHbase (φ_α z) t
    obtain ⟨G₁, hG₁eq⟩ := hStraight k a haMem
      (fun v ↦ φ_α ⁻¹' O' v)
      (fun v ↦ (hO'open v).preimage φ_α.continuous)
      (locallyFinite_preimage_continuous φ_α.continuous hO'lf)
      (fun v ↦ (g' v).comp φ_α)
      (fun v z ↦ hg'nonneg v (φ_α z))
      (fun v ↦ (tsupport_comp_subset_preimage' φ_α.continuous (g' v)).trans
        (Set.preimage_mono (hg'supp v)))
      (fun z ↦ hg'sum (φ_α z))
      (fun v z hz ↦ by rw [haVal z]; exact hO'pos v (φ_α z) hz)
      H_α hHαbase
      (fun z t v ↦ by rw [haVal z]; exact hHweights (φ_α z) t v)
    have hEqSimp : G.app (op ⦋k⦌) (α_bdry.1, β) =
        (G₁ ≫ M1.ι).app (op ⦋k⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌), β) := by
      rw [hG₁eq]
      apply Subtype.ext; ext ⟨x, w⟩
      have hId : stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (𝟙 ⦋k⦌)) = 𝟙 ⦋k⦌ :=
        Equiv.apply_symm_apply _ _
      change H ((x, w.map (stdSimplex.objEquiv α_bdry.1).toOrderHom), simplexTimeMap β w) =
        H ((x, (w.map (stdSimplex.objEquiv (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))).toOrderHom).map
          (stdSimplex.objEquiv α_bdry.1).toOrderHom), simplexTimeMap β w)
      rw [hId]
      exact congrArg (fun u ↦ H ((x, u.map (stdSimplex.objEquiv α_bdry.1).toOrderHom),
        simplexTimeMap β w)) (StdSimplex.map_id w).symm
    rw [hEqSimp]
    exact (G₁.app (op ⦋k⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌), β)).2
  let H_side : (∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (M1 : SSet.{u}) :=
    SSet.Subcomplex.lift ((∂Δ[n].ι ▷ (Δ[1] : SSet.{u})) ≫ G) (by
      rintro d _ ⟨ab, rfl⟩
      change G.app d ((∂Δ[n].ι ▷ (Δ[1] : SSet.{u})).app d ab) ∈ M1.obj d
      rw [boundaryWhiskerRight_app]
      exact hSideMem d ab)
  have hSG : (∂Δ[n].ι ▷ (Δ[1] : SSet.{u})) ≫ G = H_side ≫ M1.ι :=
    (SSet.Subcomplex.lift_ι _ _).symm
  have hH₀ : SSet.ι₀ ≫ H_side = f := by
    have : Mono M1.ι := inferInstance
    rw [← cancel_mono M1.ι, Category.assoc, ← hSG, ← Category.assoc, ι₀_whiskerRight,
      Category.assoc, hG₀, hfg]
  have hH₁ : SSet.ι₁ ≫ H_side = ∂Δ[n].ι ≫ H_top := by
    have : Mono M1.ι := inferInstance
    rw [← cancel_mono M1.ι, Category.assoc, ← hSG, ← Category.assoc, ι₁_whiskerRight,
      Category.assoc, hG₁, Category.assoc]
  exact ⟨H_top, H_side, G, hH₀, hH₁, hG₀, hG₁, hSG⟩

end LocallyFiniteMappingAndErratum

/-! ### Section 4: Base Change for Relative Geometric Realization (HTT Proposition 7.1.5.1) -/

section BaseChangeProposition7151

/-- Preimage of an open `F_σ` subset along a continuous map `p : X ⟶ Y` is an open `F_σ` subset
of `X`, giving an order-preserving map `paracompactOpens Y →o paracompactOpens X`. -/
@[expose] def openFσPreimage {X Y : TopCat.{u}} (p : X ⟶ Y) :
    paracompactOpens Y →o paracompactOpens X where
  toFun U :=
    ⟨Opens.comap p.hom U.1, by
      obtain ⟨_, K, hKclosed, hKU⟩ := U.2
      refine ⟨(Opens.comap p.hom U.1).isOpen, fun n ↦ p.hom ⁻¹' K n,
        fun n ↦ (hKclosed n).preimage p.hom.continuous, ?_⟩
      change p.hom ⁻¹' (U.1 : Set Y) = ⋃ n : ℕ, p.hom ⁻¹' K n
      rw [hKU, Set.preimage_iUnion]⟩
  monotone' _ _ h x hx := h hx

private theorem openFσPreimage_top {X Y : TopCat.{u}} (p : X ⟶ Y) :
    (openFσPreimage p ⟨⊤, univ_mem_paracompactOpenBasis⟩).1 = ⊤ := by
  ext x; change p.hom x ∈ (⊤ : Opens Y) ↔ x ∈ (⊤ : Opens X); simp

private theorem openFσPreimage_bot {X Y : TopCat.{u}} (p : X ⟶ Y) :
    (openFσPreimage p ⟨⊥, empty_mem_paracompactOpenBasis⟩).1 = ⊥ := by
  ext x; change p.hom x ∈ (⊥ : Opens Y) ↔ x ∈ (⊥ : Opens X); simp

private theorem paracompactOpens_inf_mem {Z : TopCat.{u}} (W₁ W₂ : paracompactOpens Z) :
    W₁.1 ⊓ W₂.1 ∈ paracompactOpens Z := by
  classical
  have h := intersection_mem_paracompactOpens Z ({W₁, W₂} : Finset (paracompactOpens Z))
  have hEq : RealizedCoveringNerve.intersection (id : paracompactOpens Z → paracompactOpens Z)
      ({W₁, W₂} : Finset (paracompactOpens Z)) = W₁.1 ⊓ W₂.1 := by
    ext x
    simp [RealizedCoveringNerve.mem_intersection]
  rwa [hEq] at h

/-- Opposite-category functor `q : (paracompactOpens Y)ᵒᵖ ⥤ (paracompactOpens X)ᵒᵖ` induced by
`openFσPreimage p`. -/
@[expose] def openFσPreimageOp {X Y : TopCat.{u}} (p : X ⟶ Y) :
    (paracompactOpens Y)ᵒᵖ ⥤ (paracompactOpens X)ᵒᵖ :=
  (openFσPreimage p).monotone.functor.op

/-- Pushforward of simplicial presheaves
`q_* : ((paracompactOpens X)ᵒᵖ ⥤ SSet) ⥤ ((paracompactOpens Y)ᵒᵖ ⥤ SSet)`
given by precomposition with `openFσPreimageOp p`. -/
@[expose] def pushforwardPresheaf {X Y : TopCat.{u}} (p : X ⟶ Y) :
    ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) ⥤ ((paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj (openFσPreimageOp p)

/-- Pullback of simplicial presheaves
`q^* : ((paracompactOpens Y)ᵒᵖ ⥤ SSet) ⥤ ((paracompactOpens X)ᵒᵖ ⥤ SSet)`
defined as the left Kan extension along `openFσPreimageOp p`. -/
@[expose] def pullbackPresheaf {X Y : TopCat.{u}} (p : X ⟶ Y) :
    ((paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) ⥤ ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :=
  (openFσPreimageOp p).lan

/-- The adjunction `q^* ⊣ q_*` between pullback and pushforward of simplicial presheaves on the
open `F_σ` bases. -/
def pullbackPresheafAdjunction {X Y : TopCat.{u}} (p : X ⟶ Y) :
    pullbackPresheaf p ⊣ pushforwardPresheaf p :=
  (openFσPreimageOp p).lanAdjunction SSet.{u}

/-- `q^* ⊣ q_*` is a Quillen adjunction for the projective Kan–Quillen model structures on
simplicial presheaves. -/
theorem pullbackPresheaf_isQuillenAdjunction {X Y : TopCat.{u}} (p : X ⟶ Y) :
    letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    IsQuillenAdjunction (pullbackPresheafAdjunction p) := by
  let _ := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := kanQuillenModelCategory.{u}
  exact isQuillenAdjunction_lan_projective (openFσPreimageOp p)
    (projectiveKanQuillenModelCategory_fibrations _)
    (projectiveKanQuillenModelCategory_fibrations _)
    (projectiveKanQuillenModelCategory_weakEquivalences _)
    (projectiveKanQuillenModelCategory_weakEquivalences _)

/-- Underlying fiber-product space `{ q : Z.left × X // Z.hom q.1 = p q.2 }`. -/
abbrev pullbackOverSpace {X Y : TopCat.{u}} (p : X ⟶ Y) (Z : Over Y) : Type u :=
  { q : Z.left × X // Z.hom q.1 = p q.2 }

/-- Object part of `pullbackOver p`: `{ q : Z.left × X // Z.hom q.1 = p q.2 }` over `X`. -/
@[expose] def pullbackOverObj {X Y : TopCat.{u}} (p : X ⟶ Y) (Z : Over Y) : Over X :=
  Over.mk (TopCat.ofHom (X := TopCat.of (pullbackOverSpace p Z)) (Y := X)
    ⟨fun q : pullbackOverSpace p Z ↦ q.1.2,
      continuous_snd.comp continuous_subtype_val⟩)

/-- Morphism part of `pullbackOver p`. -/
@[expose] def pullbackOverMap {X Y : TopCat.{u}} (p : X ⟶ Y) {Z W : Over Y} (f : Z ⟶ W) :
    pullbackOverObj p Z ⟶ pullbackOverObj p W :=
  Over.homMk (U := pullbackOverObj p Z) (V := pullbackOverObj p W)
    (TopCat.ofHom (X := TopCat.of (pullbackOverSpace p Z))
      (Y := TopCat.of (pullbackOverSpace p W))
      ⟨fun q : pullbackOverSpace p Z ↦ (⟨(f.left q.1.1, q.1.2), by
          have hw := ConcreteCategory.congr_hom (Over.w f) q.1.1
          exact hw.trans q.2⟩ : pullbackOverSpace p W),
        Continuous.subtype_mk
          ((f.left.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_snd.comp continuous_subtype_val))
          (fun q ↦ (ConcreteCategory.congr_hom (Over.w f) q.1.1).trans q.2)⟩)
    (by ext q; rfl)

/-- Concrete fiber-product base change functor `(-) ×_Y X : Over Y ⥤ Over X` along `p : X ⟶ Y`,
equipped with the subspace topology on `{ q : Z.left × X // Z.hom q.1 = p q.2 }`. -/
@[expose] def pullbackOver {X Y : TopCat.{u}} (p : X ⟶ Y) : Over Y ⥤ Over X where
  obj := pullbackOverObj p
  map := pullbackOverMap p
  map_id Z := by
    apply Over.OverMorphism.ext; ext q; apply Subtype.ext; rfl
  map_comp f g := by
    apply Over.OverMorphism.ext; ext q; apply Subtype.ext; rfl

/-- Projection from `((pullbackOver p).obj Z).left` to `Z.left`. -/
@[expose] def pullbackOverFst {X Y : TopCat.{u}} (p : X ⟶ Y) (Z : Over Y) :
    C(((pullbackOver p).obj Z).left, Z.left) :=
  ⟨fun q ↦ (q : pullbackOverSpace p Z).1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Projection from `((pullbackOver p).obj Z).left` to `X`. -/
@[expose] def pullbackOverSnd {X Y : TopCat.{u}} (p : X ⟶ Y) (Z : Over Y) :
    C(((pullbackOver p).obj Z).left, X) :=
  ⟨fun q ↦ (q : pullbackOverSpace p Z).1.2, continuous_snd.comp continuous_subtype_val⟩

private theorem pullbackOver_eq {X Y : TopCat.{u}} (p : X ⟶ Y) (Z : Over Y)
    (q : ((pullbackOver p).obj Z).left) :
    Z.hom (pullbackOverFst p Z q) = p (pullbackOverSnd p Z q) :=
  (q : pullbackOverSpace p Z).2

private theorem pullbackOver_ext {X Y : TopCat.{u}} (p : X ⟶ Y) (Z : Over Y)
    {q₁ q₂ : ((pullbackOver p).obj Z).left}
    (h1 : pullbackOverFst p Z q₁ = pullbackOverFst p Z q₂)
    (h2 : pullbackOverSnd p Z q₁ = pullbackOverSnd p Z q₂) : q₁ = q₂ := by
  apply Subtype.ext; exact Prod.ext h1 h2

/-- For any open subset `W ⊆ X` and `Z : Over Y`, the relative singular set
`Sing_X(Z ×_Y X, W)` is canonically isomorphic to `sliceMappingSpace (W → X → Y) Z`. -/
def relativeSingularPullbackOverIso {X Y : TopCat.{u}} (p : X ⟶ Y) (W : Opens X) (Z : Over Y) :
    relativeSingularSet ((pullbackOver p).obj Z) W ≅
      sliceMappingSpace (Over.mk (Opens.inclusion' W ≫ p)) Z where
  hom :=
    { app d := ↾fun s ↦
        ⟨(pullbackOverFst p Z).comp s.1,
          fun z ↦ (pullbackOver_eq p Z (s.1 z)).trans (congrArg p (s.2 z))⟩
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext; ext z; rfl }
  inv :=
    { app d := ↾fun s ↦
        ⟨⟨fun z ↦ (⟨(s.1 z, z.1.1), s.2 z⟩ : pullbackOverSpace p Z),
            Continuous.subtype_mk
              (s.1.continuous.prodMk (continuous_subtype_val.comp continuous_fst)) _⟩,
          fun _ ↦ rfl⟩
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext; ext z; rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z
    exact pullbackOver_ext p Z rfl (s.2 z).symm
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z; rfl

/-- Canonical pullback transformation on relative singular presheaves:
`Sing_Y(Z)|_{paracompactOpens Y} ⟶ q_* (Sing_X(Z ×_Y X)|_{paracompactOpens X})`. -/
@[expose] def singPullbackNatTrans {X Y : TopCat.{u}} (p : X ⟶ Y) (Z : Over Y) :
    letI := spacesOverBaseEnrichedOrdinaryCategory Y
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor Y (paracompactOpens Y))).obj Z ⟶
      (pushforwardPresheaf p).obj
        ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X))).obj
          ((pullbackOver p).obj Z)) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory Y
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  { app U :=
      { app d := ↾fun s ↦
          ⟨⟨fun z ↦ (⟨(s.1 (⟨p z.1.1, z.1.2⟩, z.2), z.1.1), s.2 (⟨p z.1.1, z.1.2⟩, z.2)⟩ :
                pullbackOverSpace p Z),
              Continuous.subtype_mk
                ((s.1.continuous.comp
                  ((Continuous.subtype_mk
                    (p.hom.continuous.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
                    continuous_snd)).prodMk
                  (continuous_subtype_val.comp continuous_fst)) _⟩,
            fun _ ↦ rfl⟩
        naturality {d e} k := by
          apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext; ext z; rfl }
    naturality {U V} h := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext z; rfl }

private theorem singPullbackNatTrans_naturality {X Y : TopCat.{u}} (p : X ⟶ Y)
    {Z W : Over Y} (f : Z ⟶ W) :
    letI := spacesOverBaseEnrichedOrdinaryCategory Y
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor Y (paracompactOpens Y))).map f ≫
        singPullbackNatTrans p W =
      singPullbackNatTrans p Z ≫
        (pushforwardPresheaf p).map
          ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X))).map
            ((pullbackOver p).map f)) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory Y
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  apply NatTrans.ext; funext U; apply NatTrans.ext; funext d
  apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext; ext z
  exact pullbackOver_ext p W rfl rfl

/-- **HTT Proposition 7.1.5.1 comparison morphism**:
For any continuous map `p : X ⟶ Y` and simplicial presheaf `F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}`,
the canonical lax-commutativity comparison morphism
`η_F : |q^* F|_X ⟶ |F|_Y ×_Y X` in `Over X`, adjoint to
`F ⟶ Sing_Y(|F|_Y) ⟶ q_* (Sing_X(|F|_Y ×_Y X))`. -/
def baseChangeComparison {X Y : TopCat.{u}} (p : X ⟶ Y)
    (F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) :
    (relativeRealizationFunctor X (paracompactOpens X)).obj ((pullbackPresheaf p).obj F) ⟶
      (pullbackOver p).obj ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory Y
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let compAdj := (pullbackPresheafAdjunction p).comp
    (relativeRealizationAdjunction X (paracompactOpens X))
  (compAdj.homEquiv F ((pullbackOver p).obj
      ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F))).symm
    ((relativeRealizationAdjunction Y (paracompactOpens Y)).unit.app F ≫
      singPullbackNatTrans p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F))

/-- Adjoint characterization of `baseChangeComparison p F`: under the composite adjunction
`(pullbackPresheaf p ⋙ relativeRealizationFunctor X _) ⊣ (Sing_X ⋙ pushforwardPresheaf p)`,
`baseChangeComparison p F` corresponds to `unit_Y.app F ≫ singPullbackNatTrans p |F|_Y`. -/
theorem baseChangeComparison_homEquiv {X Y : TopCat.{u}} (p : X ⟶ Y)
    (F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) :
    letI := spacesOverBaseEnrichedOrdinaryCategory Y
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    (((pullbackPresheafAdjunction p).comp
      (relativeRealizationAdjunction X (paracompactOpens X))).homEquiv F
      ((pullbackOver p).obj ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)))
      (baseChangeComparison p F) =
      (relativeRealizationAdjunction Y (paracompactOpens Y)).unit.app F ≫
        singPullbackNatTrans p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory Y
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  unfold baseChangeComparison
  exact Equiv.apply_symm_apply _ _

/-- Naturality of `baseChangeComparison p` in the simplicial presheaf `F`. -/
theorem baseChangeComparison_naturality {X Y : TopCat.{u}} (p : X ⟶ Y)
    {F G : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}} (α : F ⟶ G) :
    (relativeRealizationFunctor X (paracompactOpens X)).map ((pullbackPresheaf p).map α) ≫
        baseChangeComparison p G =
      baseChangeComparison p F ≫
        (pullbackOver p).map ((relativeRealizationFunctor Y (paracompactOpens Y)).map α) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory Y
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let compAdj := (pullbackPresheafAdjunction p).comp
    (relativeRealizationAdjunction X (paracompactOpens X))
  apply (compAdj.homEquiv F _).injective
  change compAdj.homEquiv F _
      ((pullbackPresheaf p ⋙ relativeRealizationFunctor X (paracompactOpens X)).map α ≫
        baseChangeComparison p G) =
    compAdj.homEquiv F _
      (baseChangeComparison p F ≫
        (pullbackOver p).map ((relativeRealizationFunctor Y (paracompactOpens Y)).map α))
  rw [compAdj.homEquiv_naturality_left, compAdj.homEquiv_naturality_right]
  dsimp only [compAdj, baseChangeComparison]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc]
  have hNat := (relativeRealizationAdjunction Y (paracompactOpens Y)).unit.naturality α
  dsimp only [Functor.id_map, Functor.comp_map] at hNat
  rw [hNat, Category.assoc, Category.assoc]
  exact congrArg ((relativeRealizationAdjunction Y (paracompactOpens Y)).unit.app F ≫ ·)
    (singPullbackNatTrans_naturality p
      ((relativeRealizationFunctor Y (paracompactOpens Y)).map α))

/-- Explicit evaluation of `baseChangeComparison p F` on a cell coming from `F` along `lanUnit`:
the `|F|_Y`-coordinate of `η_F` sends `(x, t)` in the cell `lanUnit(σ)` over `p⁻¹(U)` to
`(p x, t)` in the cell `σ` over `U`. -/
theorem baseChangeComparison_ι_lanUnit {X Y : TopCat.{u}} (p : X ⟶ Y)
    (F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) (U : paracompactOpens Y) (m : SimplexCategory)
    (σ : (F.obj (op U)).obj (op m)) (x : (openFσPreimage p U).1)
    (t : StdSimplex ℝ (Fin (m.len + 1))) :
    pullbackOverFst p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)
      ((baseChangeComparison p F).left
        (RelativeRealization.ι ((pullbackPresheaf p).obj F) (openFσPreimage p U) m
          ((((openFσPreimageOp p).lanUnit.app F).app (op U)).app (op m) σ) (x, t))) =
      RelativeRealization.ι F U m σ (⟨p x.1, x.2⟩, t) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory Y
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let compAdj := (pullbackPresheafAdjunction p).comp
    (relativeRealizationAdjunction X (paracompactOpens X))
  have hAdj : compAdj.homEquiv F _ (baseChangeComparison p F) =
      (relativeRealizationAdjunction Y (paracompactOpens Y)).unit.app F ≫
        singPullbackNatTrans p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F) := by
    unfold baseChangeComparison
    exact Equiv.apply_symm_apply _ _
  have hApp := congrArg (fun (η : F ⟶ (pushforwardPresheaf p).obj
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X))).obj
        ((pullbackOver p).obj ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)))) ↦
    pullbackOverFst p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)
      (((η.app (op U)).app (op m) σ).1 (x, t))) hAdj
  have hLhs : pullbackOverFst p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)
      ((((compAdj.homEquiv F _ (baseChangeComparison p F)).app (op U)).app (op m) σ).1 (x, t)) =
      pullbackOverFst p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)
        ((baseChangeComparison p F).left
          (RelativeRealization.ι ((pullbackPresheaf p).obj F) (openFσPreimage p U) m
            ((((openFσPreimageOp p).lanUnit.app F).app (op U)).app (op m) σ) (x, t))) := by
    apply congrArg (pullbackOverFst p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F))
    exact RelativeRealization.homEquiv_apply ((pullbackPresheaf p).obj F) _
      (baseChangeComparison p F) (openFσPreimage p U) m
      ((((openFσPreimageOp p).lanUnit.app F).app (op U)).app (op m) σ) (x, t)
  have hRhs : pullbackOverFst p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)
      (((((relativeRealizationAdjunction Y (paracompactOpens Y)).unit.app F ≫
        singPullbackNatTrans p ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)).app
          (op U)).app (op m) σ).1 (x, t)) =
      RelativeRealization.ι F U m σ (⟨p x.1, x.2⟩, t) := by
    exact RelativeRealization.homEquiv_apply F (RelativeRealization.obj F)
      (𝟙 (RelativeRealization.obj F)) U m σ (⟨p x.1, x.2⟩, t)
  exact hLhs.symm.trans (hApp.trans hRhs)

/-- **Left Kan extension of a cellular ordered-simplex presheaf**:
If `F = cellularPresheafOfSupport U hAnti` on `paracompactOpens Y`, then
`pullbackPresheaf p |>.obj F` is canonically isomorphic to
`cellularPresheafOfSupport (fun V₀ ↦ openFσPreimage p (U V₀)) _` on `paracompactOpens X`. -/
def lanCellularIso {X Y : TopCat.{u}} (p : X ⟶ Y)
    {V : Type u} [LinearOrder V]
    (U : Finset V → paracompactOpens Y) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀) :
    (pullbackPresheaf p).obj (cellularPresheafOfSupport U hAnti) ≅
      cellularPresheafOfSupport (fun V₀ ↦ openFσPreimage p (U V₀))
        (fun hsub ↦ (openFσPreimage p).monotone (hAnti hsub)) := by
  let F := cellularPresheafOfSupport U hAnti
  let U_X : Finset V → paracompactOpens X := fun V₀ ↦ openFσPreimage p (U V₀)
  have hAntiX : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U_X V₁ ≤ U_X V₀ :=
    fun hsub ↦ (openFσPreimage p).monotone (hAnti hsub)
  let F_X := cellularPresheafOfSupport U_X hAntiX
  -- Canonical unit `u : F ⟶ pushforwardPresheaf p F_X`.
  let u : F ⟶ (pushforwardPresheaf p).obj F_X :=
    { app U' :=
        { app d := ↾fun σ ↦ (⟨σ.1, (openFσPreimage p).monotone σ.2⟩ :
              (F_X.obj (op (openFσPreimage p U'.unop))).obj d)
          naturality {d e} k := by apply ConcreteCategory.hom_ext; intro σ; rfl }
      naturality {U₁ U₂} h := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ; rfl }
  -- Show `Hom(F_X, G) ≃ Hom(F, q_* G)` naturally in `G`.
  let eHom (G : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :
      (F_X ⟶ G) ≃ (F ⟶ (pushforwardPresheaf p).obj G) :=
    { toFun := fun α ↦ u ≫ (pushforwardPresheaf p).map α
      invFun := fun β ↦
        { app W :=
            { app d := ↾fun σ ↦
                let V₀ := orderedSimplexVertices σ.1
                let σ_top : (F.obj (op (U V₀))).obj d := ⟨σ.1, le_refl _⟩
                let val : (G.obj (op (U_X V₀))).obj d := ((β.app (op (U V₀))).app d) σ_top
                ((G.map (homOfLE σ.2).op).app d) val
              naturality {d e} k := by
                rcases d with ⟨d⟩; rcases e with ⟨e⟩; rcases k with ⟨k⟩
                apply ConcreteCategory.hom_ext; intro σ
                let V₀ := orderedSimplexVertices σ.1
                let σ' : (orderedSimplex V).obj (op e) := (orderedSimplex V).map k.op σ.1
                let V₀' := orderedSimplexVertices σ'
                have hsub : V₀' ⊆ V₀ := by
                  intro v hv
                  dsimp only [V₀', V₀, orderedSimplexVertices] at hv ⊢
                  rw [Finset.mem_image] at hv ⊢
                  rcases hv with ⟨j, _, rfl⟩
                  exact ⟨k.toOrderHom j, Finset.mem_univ _, rfl⟩
                have hleU : U V₀ ≤ U V₀' := hAnti hsub
                have hleUX : U_X V₀ ≤ U_X V₀' := hAntiX hsub
                let σ_top : (F.obj (op (U V₀))).obj (op d) := ⟨σ.1, le_refl _⟩
                let σ'_top : (F.obj (op (U V₀'))).obj (op e) := ⟨σ', le_refl _⟩
                let val : (G.obj (op (U_X V₀))).obj (op d) := ((β.app (op (U V₀))).app (op d)) σ_top
                let val' : (G.obj (op (U_X V₀'))).obj (op e) := ((β.app (op (U V₀'))).app (op e)) σ'_top
                have hFac : (homOfLE (σ.2.trans hleUX)).op =
                    (homOfLE hleUX).op ≫ (homOfLE σ.2).op := rfl
                change ((G.map (homOfLE (σ.2.trans hleUX)).op).app (op e)) val' =
                  ((G.obj W).map k.op) (((G.map (homOfLE σ.2).op).app (op d)) val)
                rw [hFac, G.map_comp]
                have hNatG := (G.map (homOfLE σ.2).op).naturality_apply k.op val
                rw [← hNatG]
                apply congrArg ((G.map (homOfLE σ.2).op).app (op e))
                have hNatβ1 := ConcreteCategory.congr_hom
                  (NatTrans.congr_app (β.naturality (homOfLE hleU).op) (op e)) σ'_top
                have hNatβ2 := (β.app (op (U V₀))).naturality_apply k.op σ_top
                have hEqF : ((F.map (homOfLE hleU).op).app (op e)) σ'_top =
                    ((F.obj (op (U V₀))).map k.op) σ_top := rfl
                exact hNatβ1.symm.trans (by
                  change ((β.app (op (U V₀))).app (op e))
                      (((F.map (homOfLE hleU).op).app (op e)) σ'_top) = _
                  rw [hEqF]
                  exact hNatβ2) }
          naturality {W₁ W₂} h := by
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
            let V₀ := orderedSimplexVertices σ.1
            let σ_top : (F.obj (op (U V₀))).obj d := ⟨σ.1, le_refl _⟩
            let val : (G.obj (op (U_X V₀))).obj d := ((β.app (op (U V₀))).app d) σ_top
            have hle : W₂.unop ≤ U_X V₀ := (leOfHom h.unop).trans σ.2
            have hFac : (homOfLE hle).op = (homOfLE σ.2).op ≫ h := rfl
            change ((G.map (homOfLE hle).op).app d) val =
              ((G.map h).app d) (((G.map (homOfLE σ.2).op).app d) val)
            rw [hFac, G.map_comp]; rfl }
      left_inv := fun α ↦ by
        apply NatTrans.ext; funext W; apply NatTrans.ext; funext d
        apply ConcreteCategory.hom_ext; intro σ
        let V₀ := orderedSimplexVertices σ.1
        let σ_topX : (F_X.obj (op (U_X V₀))).obj d := ⟨σ.1, le_refl _⟩
        have hNatα := ConcreteCategory.congr_hom
          (NatTrans.congr_app (α.naturality (homOfLE σ.2).op) d) σ_topX
        exact hNatα.symm
      right_inv := fun β ↦ by
        apply NatTrans.ext; funext U'; apply NatTrans.ext; funext d
        apply ConcreteCategory.hom_ext; intro σ
        let V₀ := orderedSimplexVertices σ.1
        let σ_top : (F.obj (op (U V₀))).obj d := ⟨σ.1, le_refl _⟩
        have hNatβ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (β.naturality (homOfLE σ.2).op) d) σ_top
        exact hNatβ.symm }
  let e (G : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :
      ((pullbackPresheaf p).obj F ⟶ G) ≃ (F_X ⟶ G) :=
    ((pullbackPresheafAdjunction p).homEquiv F G).trans (eHom G).symm
  have hnat : ∀ {G₁ G₂ : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
      (f : (pullbackPresheaf p).obj F ⟶ G₁) (g : G₁ ⟶ G₂),
      e G₂ (f ≫ g) = e G₁ f ≫ g := by
    intro G₁ G₂ f g
    apply (eHom G₂).injective
    dsimp only [e, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply, (pullbackPresheafAdjunction p).homEquiv_naturality_right]
    dsimp only [eHom, Equiv.coe_fn_mk]
    rw [Functor.map_comp, ← Category.assoc]
    congr 1
    exact (Equiv.apply_symm_apply (eHom G₁) _).symm
  exact
    { hom := (e F_X).symm (𝟙 F_X)
      inv := e ((pullbackPresheaf p).obj F) (𝟙 ((pullbackPresheaf p).obj F))
      hom_inv_id := by
        apply (e ((pullbackPresheaf p).obj F)).injective
        rw [hnat, Equiv.apply_symm_apply, Category.id_comp]
      inv_hom_id := by
        rw [← hnat (𝟙 ((pullbackPresheaf p).obj F)) ((e F_X).symm (𝟙 F_X)),
          Category.id_comp, Equiv.apply_symm_apply] }

private theorem lanCellularIso_inv_app_lanUnit {X Y : TopCat.{u}} (p : X ⟶ Y)
    {V : Type u} [LinearOrder V]
    (U : Finset V → paracompactOpens Y) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (U' : paracompactOpens Y) (d : SimplexCategoryᵒᵖ)
    (σ : ((cellularPresheafOfSupport U hAnti).obj (op U')).obj d) :
    ((lanCellularIso p U hAnti).hom.app (op (openFσPreimage p U'))).app d
      ((((openFσPreimageOp p).lanUnit.app (cellularPresheafOfSupport U hAnti)).app (op U')).app d σ) =
      ⟨σ.1, (openFσPreimage p).monotone σ.2⟩ := by
  let F := cellularPresheafOfSupport U hAnti
  let U_X : Finset V → paracompactOpens X := fun V₀ ↦ openFσPreimage p (U V₀)
  have hAntiX : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U_X V₁ ≤ U_X V₀ :=
    fun hsub ↦ (openFσPreimage p).monotone (hAnti hsub)
  let F_X := cellularPresheafOfSupport U_X hAntiX
  let u : F ⟶ (pushforwardPresheaf p).obj F_X :=
    { app W :=
        { app m := ↾fun τ ↦ (⟨τ.1, (openFσPreimage p).monotone τ.2⟩ :
              (F_X.obj (op (openFσPreimage p W.unop))).obj m)
          naturality {m₁ m₂} k := by apply ConcreteCategory.hom_ext; intro τ; rfl }
      naturality {W₁ W₂} h := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro τ; rfl }
  have hUnit : ((pullbackPresheafAdjunction p).homEquiv F F_X) (lanCellularIso p U hAnti).hom = u := by
    change ((pullbackPresheafAdjunction p).homEquiv F F_X)
      (((pullbackPresheafAdjunction p).homEquiv F F_X).symm (u ≫ (pushforwardPresheaf p).map (𝟙 F_X))) = u
    rw [Equiv.apply_symm_apply, (pushforwardPresheaf p).map_id, Category.comp_id]
  have hApp := congrArg (fun (η : F ⟶ (pushforwardPresheaf p).obj F_X) ↦
    ((η.app (op U')).app d) σ) hUnit
  exact hApp

private theorem lanCellularIso_inv_on_top {X Y : TopCat.{u}} (p : X ⟶ Y)
    {V : Type u} [LinearOrder V]
    (U : Finset V → paracompactOpens Y) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (W : paracompactOpens X) (d : SimplexCategoryᵒᵖ)
    (σ : ((cellularPresheafOfSupport (fun V₀ ↦ openFσPreimage p (U V₀))
      (fun hsub ↦ (openFσPreimage p).monotone (hAnti hsub))).obj (op W)).obj d) :
    ((lanCellularIso p U hAnti).inv.app (op W)).app d σ =
      ((((pullbackPresheaf p).obj (cellularPresheafOfSupport U hAnti)).map
        (homOfLE σ.2).op).app d)
        ((((openFσPreimageOp p).lanUnit.app (cellularPresheafOfSupport U hAnti)).app
          (op (U (orderedSimplexVertices σ.1)))).app d ⟨σ.1, le_refl _⟩) := by
  let F := cellularPresheafOfSupport U hAnti
  let U_X : Finset V → paracompactOpens X := fun V₀ ↦ openFσPreimage p (U V₀)
  have hAntiX : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U_X V₁ ≤ U_X V₀ :=
    fun hsub ↦ (openFσPreimage p).monotone (hAnti hsub)
  let F_X := cellularPresheafOfSupport U_X hAntiX
  let V₀ := orderedSimplexVertices σ.1
  let σ_top : (F.obj (op (U V₀))).obj d := ⟨σ.1, le_refl _⟩
  let σ_topX : (F_X.obj (op (U_X V₀))).obj d := ⟨σ.1, le_refl _⟩
  have h1 := lanCellularIso_inv_app_lanUnit p U hAnti (U V₀) d σ_top
  have h2 := congrArg (((lanCellularIso p U hAnti).inv.app (op (U_X V₀))).app d) h1
  have hInvHom : (((lanCellularIso p U hAnti).inv.app (op (U_X V₀))).app d)
      ((((lanCellularIso p U hAnti).hom.app (op (U_X V₀))).app d)
        ((((openFσPreimageOp p).lanUnit.app F).app (op (U V₀))).app d σ_top)) =
      (((openFσPreimageOp p).lanUnit.app F).app (op (U V₀))).app d σ_top :=
    congrArg (fun (η : (pullbackPresheaf p).obj F ⟶ (pullbackPresheaf p).obj F) ↦
      ((η.app (op (U_X V₀))).app d)
        ((((openFσPreimageOp p).lanUnit.app F).app (op (U V₀))).app d σ_top))
      (lanCellularIso p U hAnti).hom_inv_id
  have hTopEq : (((lanCellularIso p U hAnti).inv.app (op (U_X V₀))).app d) σ_topX =
      (((openFσPreimageOp p).lanUnit.app F).app (op (U V₀))).app d σ_top :=
    h2.symm.trans hInvHom
  have hNat := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((lanCellularIso p U hAnti).inv.naturality (homOfLE σ.2).op) d) σ_topX
  exact hNat.trans (congrArg ((((pullbackPresheaf p).obj F).map (homOfLE σ.2).op).app d) hTopEq)

/-- Isomorphism of a simplicial set onto the range subcomplex of a monomorphism. -/
private def isoRangeOfMono {A B : SSet.{u}} (φ : A ⟶ B) [Mono φ] :
    A ≅ (Subcomplex.range φ : SSet.{u}) where
  hom :=
    { app d := ↾fun a ↦ ⟨φ.app d a, ⟨a, rfl⟩⟩
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro a; apply Subtype.ext
        exact φ.naturality_apply k a }
  inv :=
    { app d := ↾fun b ↦ b.2.choose
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro b
        have hInj : Function.Injective (φ.app e) :=
          (mono_iff_injective (φ.app e)).1 inferInstance
        apply hInj
        have h1 : φ.app e (((Subcomplex.range φ : SSet.{u}).map k b).2.choose) =
            B.map k b.1 := ((Subcomplex.range φ : SSet.{u}).map k b).2.choose_spec
        have h2 : φ.app e (A.map k b.2.choose) = B.map k (φ.app d b.2.choose) :=
          φ.naturality_apply k b.2.choose
        rw [b.2.choose_spec] at h2
        exact h1.trans h2.symm }
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
    have hInj : Function.Injective (φ.app d) :=
      (mono_iff_injective (φ.app d)).1 inferInstance
    apply hInj
    exact (⟨a, rfl⟩ : φ.app d a ∈ (Subcomplex.range φ).obj d).choose_spec
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro b
    apply Subtype.ext
    exact b.2.choose_spec

private theorem kanComplex_of_iso {A B : SSet.{u}} (e : A ≅ B) [A.KanComplex] :
    B.KanComplex := by
  apply SSet.KanComplex.iff.2
  intro n i f hf
  have hg : SSet.horn.IsCompatible (fun j hj ↦ f j hj ≫ e.inv) := by
    obtain ⟨h, hh⟩ := hf.exists_desc
    simpa only [← Category.assoc, hh] using SSet.horn.IsCompatible.of_hom (h ≫ e.inv)
  obtain ⟨g, hgf⟩ := SSet.KanComplex.iff.1 inferInstance (fun j hj ↦ f j hj ≫ e.inv) hg
  refine ⟨g ≫ e.hom, fun j hj ↦ ?_⟩
  rw [← Category.assoc, hgf j hj, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- **Cellular case of HTT Proposition 7.1.5.1**:
For paracompact Hausdorff `X, Y`, continuous `p : X ⟶ Y`, and a cellular ordered-simplex presheaf
`F = cellularPresheafOfSupport U hAnti` with `(U ∅).1 = ⊤`, the base-change comparison morphism
`baseChangeComparison p F : |q^* F|_X ⟶ |F|_Y ×_Y X` is a weak equivalence in
`spacesOverBaseModelCategory X (paracompactOpens X)`. -/
theorem isWeakEquivalence_baseChangeComparison_cellular
    {X Y : TopCat.{u}} [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    (p : X ⟶ Y)
    {V : Type u} [LinearOrder V]
    (U : Finset V → paracompactOpens Y) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (hTop : (U ∅).1 = ⊤) :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    WeakEquivalence (baseChangeComparison p (cellularPresheafOfSupport U hAnti)) := by
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let F := cellularPresheafOfSupport U hAnti
  let U_X : Finset V → paracompactOpens X := fun V₀ ↦ openFσPreimage p (U V₀)
  have hAntiX : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U_X V₁ ≤ U_X V₀ :=
    fun hsub ↦ (openFσPreimage p).monotone (hAnti hsub)
  let F_X := cellularPresheafOfSupport U_X hAntiX
  let ι_Y := cellularPresheafOfSupport_ι U hAnti
  let ι_X := cellularPresheafOfSupport_ι U_X hAntiX
  have : Mono ι_Y := mono_cellularPresheafOfSupport_ι U hAnti
  have : Mono ι_X := mono_cellularPresheafOfSupport_ι U_X hAntiX
  have hInterY : ∀ W₁ W₂ : paracompactOpens Y, W₁.1 ⊓ W₂.1 ∈ paracompactOpens Y :=
    fun W₁ W₂ ↦ paracompactOpens_inf_mem W₁ W₂
  have hInterX : ∀ W₁ W₂ : paracompactOpens X, W₁.1 ⊓ W₂.1 ∈ paracompactOpens X :=
    fun W₁ W₂ ↦ paracompactOpens_inf_mem W₁ W₂
  -- Pass across the isomorphism `lanCellularIso p U hAnti : q^* F ≅ F_X`.
  let e : (relativeRealizationFunctor X (paracompactOpens X)).obj ((pullbackPresheaf p).obj F) ≅
      (relativeRealizationFunctor X (paracompactOpens X)).obj F_X :=
    (relativeRealizationFunctor X (paracompactOpens X)).mapIso (lanCellularIso p U hAnti)
  let ψ : (relativeRealizationFunctor X (paracompactOpens X)).obj F_X ⟶
      (pullbackOver p).obj ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F) :=
    e.inv ≫ baseChangeComparison p F
  suffices hψ : WeakEquivalence ψ by
    have hfac : baseChangeComparison p F = e.hom ≫ ψ := by
      simp [ψ]
    rw [hfac, weakEquivalence_iff]
    exact (weakEquivalences (Over X)).comp_mem e.hom ψ
      ((weakEquivalence_iff e.hom).1 inferInstance) ((weakEquivalence_iff ψ).1 hψ)
  -- Compute `ψ` explicitly on every cell of `|F_X|_X`.
  have hψCell : ∀ (W : paracompactOpens X) (m : SimplexCategory) (σ : (F_X.obj (op W)).obj (op m))
      (x : W.1) (t : StdSimplex ℝ (Fin (m.len + 1))),
      pullbackOverFst p (RelativeRealization.obj F)
          (ψ.left (RelativeRealization.ι F_X W m σ (x, t))) =
        RelativeRealization.ι F (U (orderedSimplexVertices σ.1)) m ⟨σ.1, le_refl _⟩
          (⟨p x.1, σ.2 x.2⟩, t) := by
    intro W m σ x t
    let V₀ := orderedSimplexVertices σ.1
    have hMap1 : e.inv.left (RelativeRealization.ι F_X W m σ (x, t)) =
        RelativeRealization.ι ((pullbackPresheaf p).obj F) W m
          (((lanCellularIso p U hAnti).inv.app (op W)).app (op m) σ) (x, t) :=
      RelativeRealization.homEquiv_apply F_X _ e.inv W m σ (x, t)
    have hMap2 : RelativeRealization.ι ((pullbackPresheaf p).obj F) W m
        (((lanCellularIso p U hAnti).inv.app (op W)).app (op m) σ) (x, t) =
        RelativeRealization.ι ((pullbackPresheaf p).obj F) (U_X V₀) m
          ((((openFσPreimageOp p).lanUnit.app F).app (op (U V₀))).app (op m) ⟨σ.1, le_refl _⟩)
          (⟨x.1, σ.2 x.2⟩, t) := by
      rw [lanCellularIso_inv_on_top p U hAnti W (op m) σ]
      exact RelativeRealization.ι_restrict ((pullbackPresheaf p).obj F) (homOfLE σ.2) m
        ((((openFσPreimageOp p).lanUnit.app F).app (op (U V₀))).app (op m) ⟨σ.1, le_refl _⟩) x t
    change pullbackOverFst p (RelativeRealization.obj F)
        ((baseChangeComparison p F).left (e.inv.left (RelativeRealization.ι F_X W m σ (x, t)))) = _
    rw [hMap1, hMap2]
    exact baseChangeComparison_ι_lanUnit p F (U V₀) m ⟨σ.1, le_refl _⟩ ⟨x.1, σ.2 x.2⟩ t
  -- Hence `ψ` preserves base (via `p`) and all barycentric weights!
  have hψBase : ∀ z : RelativeRealization.Space F_X,
      RelativeRealization.base F (pullbackOverFst p (RelativeRealization.obj F) (ψ.left z)) =
        p (RelativeRealization.base F_X z) := by
    intro z
    exact (pullbackOver_eq p (RelativeRealization.obj F) (ψ.left z)).trans
      (congrArg p (ConcreteCategory.congr_hom (Over.w ψ) z))
  have hψWeights : ∀ z : RelativeRealization.Space F_X,
      relWeights ι_Y (pullbackOverFst p (RelativeRealization.obj F) (ψ.left z)) =
        relWeights ι_X z := by
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with ⟨⟨W, m, σ⟩, ⟨x, t⟩⟩
      change relWeights ι_Y (pullbackOverFst p (RelativeRealization.obj F)
          (ψ.left (RelativeRealization.ι F_X W m σ (x, t)))) =
        relWeights ι_X (RelativeRealization.ι F_X W m σ (x, t))
      rw [hψCell W m σ x t]
      exact (relWeights_ι ι_Y (U (orderedSimplexVertices σ.1)) m ⟨σ.1, le_refl _⟩
        ⟨p x.1, σ.2 x.2⟩ t).trans rfl
  -- Consequently `ψ.left` is injective on points!
  have hψInj : Function.Injective ψ.left := by
    intro z₁ z₂ hEq
    apply relSpace_ext ι_X hInterX
    · have h2 := congrArg (pullbackOverSnd p (RelativeRealization.obj F)) hEq
      have hb₁ : pullbackOverSnd p (RelativeRealization.obj F) (ψ.left z₁) =
          RelativeRealization.base F_X z₁ := ConcreteCategory.congr_hom (Over.w ψ) z₁
      have hb₂ : pullbackOverSnd p (RelativeRealization.obj F) (ψ.left z₂) =
          RelativeRealization.base F_X z₂ := ConcreteCategory.congr_hom (Over.w ψ) z₂
      exact hb₁.symm.trans (h2.trans hb₂)
    · rw [← hψWeights z₁, ← hψWeights z₂, hEq]
  -- Verify weak equivalence over every `W : paracompactOpens X`.
  rw [weakEquivalence_iff, spacesOverBaseModelCategory_weakEquivalences]
  intro W
  let p_W : Over Y := Over.mk (Opens.inclusion' W.1 ≫ p)
  have : T2Space p_W.left := inferInstanceAs (T2Space W.1)
  have : ParacompactSpace p_W.left := paracompactSpace_of_mem_paracompactOpenBasis W.2
  let isoW := relativeSingularPullbackOverIso p W.1
    ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F)
  let φ : relativeSingularSet ((relativeRealizationFunctor X (paracompactOpens X)).obj F_X) W.1 ⟶
      sliceMappingSpace p_W ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F) :=
    relativeSingularPostcomp ψ W.1 ≫ isoW.hom
  suffices hφ : simplicialGeometricWeakEquivalences φ by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hφ ⊢
    have hcomp : toKanHomotopyCategory.map (relativeSingularPostcomp ψ W.1) ≫
        toKanHomotopyCategory.map isoW.hom = toKanHomotopyCategory.map φ := by
      rw [← Functor.map_comp]
    have : IsIso (toKanHomotopyCategory.map (relativeSingularPostcomp ψ W.1) ≫
        toKanHomotopyCategory.map isoW.hom) := by rw [hcomp]; exact hφ
    exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map (relativeSingularPostcomp ψ W.1))
      (toKanHomotopyCategory.map isoW.hom)
  -- `φ` is a monomorphism (since `ψ.left` is injective).
  have hφMono : Mono φ := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro s₁ s₂ hEq
    apply Subtype.ext; ext z
    apply hψInj
    apply pullbackOver_ext p (RelativeRealization.obj F)
    · exact congrArg (fun (s : SliceMappingSimplex p_W (RelativeRealization.obj F) d.unop) ↦ s.1 z)
        hEq
    · exact (ConcreteCategory.congr_hom (Over.w ψ) (s₁.1 z)).trans
        ((s₁.2 z).trans ((s₂.2 z).symm.trans (ConcreteCategory.congr_hom (Over.w ψ) (s₂.1 z)).symm))
  -- Factor `φ` through its image subcomplex `M1 := Subcomplex.range φ`.
  let M1 := Subcomplex.range φ
  let eM1 := isoRangeOfMono φ
  have hφFac : φ = eM1.hom ≫ M1.ι := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s; rfl
  -- `M1` is a Kan complex because `relativeSingularSet |F_X|_X W` is a Kan complex.
  have : (relativeSingularSet
      ((relativeRealizationFunctor X (paracompactOpens X)).obj F_X) W.1).KanComplex :=
    sliceMappingSpace_kanComplex (Over.mk (Opens.inclusion' W.1)) (RelativeRealization.obj F_X)
  have hKanM1 : (M1 : SSet.{u}).KanComplex := kanComplex_of_iso eM1
  -- Apply HTT Remark 7.1.5.3 (`simplicialGeometricWeakEquivalences_of_straightLineClosed`) to `M1`.
  have hM1WE : simplicialGeometricWeakEquivalences M1.ι := by
    refine @simplicialGeometricWeakEquivalences_of_straightLineClosed _ _ hInterY _ _ U hAnti
      hTop p_W _ _ M1 hKanM1 ?_ (ContinuousMap.id unitInterval) rfl rfl ?_
    · -- `Map^0 ≤ M1`: lift locally-finite-support simplices to `|F_X|_X` via `exists_continuous_of_locallyFiniteSupport`.
      rintro ⟨m⟩ τ ⟨O, hOopen, hOlf, hOsupp, hOinter⟩
      let Z := p_W.left × StdSimplex ℝ (Fin (m.len + 1))
      let g : V → C(Z, ℝ) := fun v ↦
        ⟨fun z ↦ (relWeights ι_Y (τ.1 z)).weights v,
          (continuous_relWeight ι_Y v).comp τ.1.continuous⟩
      have hgnonneg : ∀ v z, 0 ≤ g v z := fun v z ↦ (relWeights ι_Y (τ.1 z)).nonneg v
      have hgsupp : ∀ v, tsupport (g v) ⊆ O v := hOsupp
      have hgsum : ∀ z, ∑' v, g v z = 1 := fun z ↦
        (tsum_eq_sum (s := (relWeights ι_Y (τ.1 z)).weights.support) fun v hv ↦
          Finsupp.notMem_support_iff.1 hv).trans (relWeights ι_Y (τ.1 z)).total
      let b : C(Z, X) := (Opens.inclusion' W.1).hom.comp ContinuousMap.fst
      have hOinterX : ∀ V₀ : Finset V, (⋂ v ∈ V₀, O v) ⊆ b ⁻¹' (U_X V₀).1 := fun V₀ z hz ↦
        hOinter V₀ hz
      obtain ⟨f_X, hfXbase, hfXweights⟩ :=
        exists_continuous_of_locallyFiniteSupport hInterX U_X hAntiX b g hgnonneg hgsum O
          hOopen hOlf hgsupp hOinterX
      let s_X : RelativeSingularSimplex (RelativeRealization.obj F_X) W.1 m :=
        ⟨f_X, fun z ↦ hfXbase z⟩
      refine ⟨s_X, ?_⟩
      apply Subtype.ext; ext z
      apply relSpace_ext ι_Y hInterY
      · exact (hψBase (f_X z)).trans ((congrArg p (hfXbase z)).trans (τ.2 z).symm)
      · apply StdSimplex.weights_inj.1; ext v
        change (relWeights ι_Y (pullbackOverFst p (RelativeRealization.obj F) (ψ.left (f_X z)))).weights v =
          (relWeights ι_Y (τ.1 z)).weights v
        rw [hψWeights (f_X z), hfXweights z v]
        rfl
    · -- Straight-line homotopy closure of `M1`: lift the homotopy directly into `|F_X|_X`.
      intro m a ha O' hO'open hO'lf g' hg'nonneg hg'supp hg'sum hO'pos H hHbase hHweights
      obtain ⟨s_X, hs_X⟩ := ha
      have haEq : ∀ z, pullbackOverFst p (RelativeRealization.obj F) (ψ.left (s_X.1 z)) = a.1 z :=
        fun z ↦
          congrArg (fun (s : SliceMappingSimplex p_W (RelativeRealization.obj F) ⦋m⦌) ↦ s.1 z) hs_X
      have hO'posX : ∀ v, ∀ z ∈ O' v, 0 < (relWeights ι_X (s_X.1 z)).weights v := by
        intro v z hz
        rw [← hψWeights (s_X.1 z), haEq z]
        exact hO'pos v z hz
      obtain ⟨H_X, hHXbase0, hHXweights⟩ :=
        exists_locallyFinite_straightHomotopy ι_X hInterX s_X.1 O' hO'open hO'lf g'
          hg'nonneg hg'supp hg'sum hO'posX (ContinuousMap.id unitInterval)
      have hHXbase : ∀ z t, (RelativeRealization.obj F_X).hom (H_X (z, t)) = z.1.1 :=
        fun z t ↦ (hHXbase0 z t).trans (s_X.2 z)
      let G_X : (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
          relativeSingularSet (RelativeRealization.obj F_X) W.1 :=
        cylOfHomotopy (p := Over.mk (Opens.inclusion' W.1)) (q := RelativeRealization.obj F_X)
          H_X hHXbase
      refine ⟨G_X ≫ eM1.hom, ?_⟩
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
      apply Subtype.ext; ext ⟨x, w⟩
      apply relSpace_ext ι_Y hInterY
      · have h1 := hψBase (H_X ((x, w.map (stdSimplex.objEquiv α).toOrderHom), simplexTimeMap β w))
        have h2 := hHXbase (x, w.map (stdSimplex.objEquiv α).toOrderHom) (simplexTimeMap β w)
        exact h1.trans ((congrArg p h2).trans
          (hHbase (x, w.map (stdSimplex.objEquiv α).toOrderHom) (simplexTimeMap β w)).symm)
      · apply StdSimplex.weights_inj.1; ext v
        change (relWeights ι_Y (pullbackOverFst p (RelativeRealization.obj F)
            (ψ.left (H_X ((x, w.map (stdSimplex.objEquiv α).toOrderHom),
              simplexTimeMap β w))))).weights v =
          (relWeights ι_Y (H ((x, w.map (stdSimplex.objEquiv α).toOrderHom),
            simplexTimeMap β w))).weights v
        rw [hψWeights, hHXweights, hHweights, ← hψWeights]
        congr 2
        exact congrArg (fun q ↦ (relWeights ι_Y q).weights v)
          (haEq (x, w.map (stdSimplex.objEquiv α).toOrderHom))
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, hφFac, Functor.map_comp]
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hM1WE
  infer_instance

/-! #### Homotopy invariance on projectively cofibrant presheaves -/

/-- Explicit isomorphism `OverTensor.obj A Δ[0] ≅ A` in `Over Y`. -/
private def overTensorPointIso {Y : TopCat.{u}} (A : Over Y) :
    ((overTensorBifunctor Y).obj A).obj (Δ[0] : SSet.{u}) ≅ A :=
  overTensorSimplexIso Y A ⦋0⦌ ≪≫
    { hom := Over.homMk (TopCat.ofHom ContinuousMap.fst) (by ext ⟨a, _⟩; rfl)
      inv := Over.homMk (TopCat.ofHom
        ((ContinuousMap.id A.left).prodMk (ContinuousMap.const _ (StdSimplex.single (0 : Fin 1)))))
        (by ext a; rfl)
      hom_inv_id := by
        apply Over.OverMorphism.ext; ext ⟨a, w⟩
        apply Prod.ext
        · rfl
        · apply StdSimplex.weights_inj.1; ext i
          fin_cases i
          have htot := w.total
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at htot
          simp [StdSimplex.single]
      inv_hom_id := by
        apply Over.OverMorphism.ext; ext a; rfl }

/-- `stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) : Δ[0] ⟶ Δ[1]` is an anodyne extension
(isomorphic to the horn inclusion `Λ[1, 0].ι`). -/
private theorem anodyneExtensions_δ₁ :
    anodyneExtensions (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  let e : (Δ[0] : SSet.{u}) ≅ (Λ[1, (0 : Fin 2)] : SSet.{u}) :=
    { hom :=
        { app d := ↾fun _ ↦ ⟨stdSimplex.const 1 (0 : Fin 2) d, by
            rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
            refine ⟨⟨1, by decide⟩, ?_⟩
            rw [stdSimplex.mem_face_iff]; intro j
            rw [Finset.mem_compl, Finset.mem_singleton]
            change (0 : Fin 2) ≠ (1 : Fin 2)
            decide⟩
          naturality {d e} k := by
            apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
            apply stdSimplex.objEquiv.injective; ext j; rfl }
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨α, hα⟩
        apply Subtype.ext; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
        rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hα
        rcases hα with ⟨⟨k, hk⟩, hface⟩
        have hk1 : k = 1 := by
          fin_cases k
          · exact absurd rfl hk
          · rfl
        subst hk1
        rw [stdSimplex.mem_face_iff] at hface
        have hne : (stdSimplex.objEquiv α).toOrderHom j ≠ 1 := fun h ↦ by
          have := hface j
          rw [Finset.mem_compl, Finset.mem_singleton] at this
          exact this h
        match hval : (stdSimplex.objEquiv α).toOrderHom j with
        | 0 => rfl
        | 1 => exact absurd hval hne }
  have hFac : (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      e.hom ≫ Λ[1, (0 : Fin 2)].ι := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv α).toOrderHom j) = 0
    have h0 : (stdSimplex.objEquiv α).toOrderHom j = 0 := Fin.eq_zero _
    rw [h0]; rfl
  rw [hFac]
  have hHorn : anodyneExtensions (Λ[1, (0 : Fin 2)].ι : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ Δ[1]) :=
    SSet.anodyneExtensions.horn_ι (0 : Fin 2)
  have hIso : anodyneExtensions e.hom :=
    let _ : IsIso e.hom := Iso.isIso_hom e
    MorphismProperty.of_isIso _ e.hom
  exact MorphismProperty.comp_mem _ _ _ hIso hHorn

/-- The endpoint inclusion `Δ[0] ⨿ Δ[0] ⟶ Δ[1]` is a monomorphism in `SSet` (it factors as an
isomorphism `Δ[0] ⨿ Δ[0] ≅ ∂Δ[1]` followed by `∂Δ[1].ι`). -/
private theorem mono_coprod_δ₁_δ₀ :
    Mono (coprod.desc
      (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
  let d1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
  let d0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
  let m0 : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
    { app d := ↾fun _ ↦ ⟨stdSimplex.const 1 (0 : Fin 2) d, by
        rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
        refine ⟨(1 : Fin 2), ?_⟩
        rw [stdSimplex.mem_face_iff]; intro j
        rw [Finset.mem_compl, Finset.mem_singleton]
        change (0 : Fin 2) ≠ (1 : Fin 2); decide⟩
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
        apply stdSimplex.objEquiv.injective; ext j; rfl }
  let m1 : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
    { app d := ↾fun _ ↦ ⟨stdSimplex.const 1 (1 : Fin 2) d, by
        rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
        refine ⟨(0 : Fin 2), ?_⟩
        rw [stdSimplex.mem_face_iff]; intro j
        rw [Finset.mem_compl, Finset.mem_singleton]
        change (1 : Fin 2) ≠ (0 : Fin 2); decide⟩
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
        apply stdSimplex.objEquiv.injective; ext j; rfl }
  have hBdryConst : ∀ (d : SimplexCategoryᵒᵖ) (α : (∂Δ[1] : SSet.{u}).obj d),
      (∀ j, (stdSimplex.objEquiv α.1).toOrderHom j = 0) ∨
      (∀ j, (stdSimplex.objEquiv α.1).toOrderHom j = 1) := by
    rintro d ⟨α, hα⟩
    rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hα
    rcases hα with ⟨k, hface⟩
    rw [stdSimplex.mem_face_iff] at hface
    fin_cases k
    · right; intro j
      have hne : (stdSimplex.objEquiv α).toOrderHom j ≠ 0 := by
        have := hface j; rw [Finset.mem_compl, Finset.mem_singleton] at this; exact this
      match hval : (stdSimplex.objEquiv α).toOrderHom j with
      | 0 => exact absurd hval hne
      | 1 => rfl
    · left; intro j
      have hne : (stdSimplex.objEquiv α).toOrderHom j ≠ 1 := by
        have := hface j; rw [Finset.mem_compl, Finset.mem_singleton] at this; exact this
      match hval : (stdSimplex.objEquiv α).toOrderHom j with
      | 0 => rfl
      | 1 => exact absurd hval hne
  let invB : (∂Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0] :=
    { app d := ↾fun α ↦
        if (stdSimplex.objEquiv α.1).toOrderHom 0 = 0 then
          (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)
        else
          (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro α
        change (if (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map k α).1).toOrderHom 0 = 0 then
            (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app e (stdSimplex.const 0 0 e)
          else (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app e (stdSimplex.const 0 0 e)) =
          ((Δ[0] : SSet.{u}) ⨿ Δ[0]).map k
            (if (stdSimplex.objEquiv α.1).toOrderHom 0 = 0 then
              (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)
            else (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d))
        rcases hBdryConst d α with h0 | h1
        · have h0' : (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map k α).1).toOrderHom 0 = 0 :=
            h0 (k.unop.toOrderHom 0)
          have h0d : (stdSimplex.objEquiv α.1).toOrderHom 0 = 0 := h0 0
          simp only [h0', h0d, ↓reduceIte]
          exact (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).naturality_apply k
            (stdSimplex.const 0 0 d)
        · have h1' : (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map k α).1).toOrderHom 0 ≠ 0 := by
            rw [show (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map k α).1).toOrderHom 0 = 1 from
              h1 (k.unop.toOrderHom 0)]
            decide
          have h1d : (stdSimplex.objEquiv α.1).toOrderHom 0 ≠ 0 := by rw [h1 0]; decide
          simp only [h1', h1d, ↓reduceIte]
          exact (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).naturality_apply k
            (stdSimplex.const 0 0 d) }
  let eBdry : (Δ[0] : SSet.{u}) ⨿ Δ[0] ≅ (∂Δ[1] : SSet.{u}) :=
    { hom := coprod.desc m0 m1
      inv := invB
      hom_inv_id := by
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc, Category.comp_id]
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
          have ha : a = stdSimplex.const 0 0 d := by
            apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
            apply OrderHom.ext; funext j; exact Fin.eq_zero _
          subst ha
          change (if (0 : Fin 2) = 0 then
              (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)
            else (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)) =
            (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)
          simp
        · rw [coprod.inr_desc_assoc, Category.comp_id]
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
          have ha : a = stdSimplex.const 0 0 d := by
            apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
            apply OrderHom.ext; funext j; exact Fin.eq_zero _
          subst ha
          change (if (1 : Fin 2) = 0 then
              (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)
            else (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)) =
            (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app d (stdSimplex.const 0 0 d)
          simp
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
        rcases hBdryConst d α with h0 | h1
        · have h0d : (stdSimplex.objEquiv α.1).toOrderHom 0 = 0 := h0 0
          change ((coprod.desc m0 m1).app d (if (stdSimplex.objEquiv α.1).toOrderHom 0 = 0 then _ else _)) = α
          simp only [h0d, ↓reduceIte]
          have hInl := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc m0 m1) d)
            (stdSimplex.const 0 0 d)
          refine hInl.trans ?_
          apply Subtype.ext; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
          exact (h0 j).symm
        · have h1d : (stdSimplex.objEquiv α.1).toOrderHom 0 ≠ 0 := by rw [h1 0]; decide
          change ((coprod.desc m0 m1).app d (if (stdSimplex.objEquiv α.1).toOrderHom 0 = 0 then _ else _)) = α
          simp only [h1d, ↓reduceIte]
          have hInr := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc m0 m1) d)
            (stdSimplex.const 0 0 d)
          refine hInr.trans ?_
          apply Subtype.ext; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
          exact (h1 j).symm }
  have hFac : coprod.desc d1 d0 = eBdry.hom ≫ ∂Δ[1].ι := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc, coprod.inl_desc_assoc]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext j
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom j) = 0
      rw [Fin.eq_zero ((stdSimplex.objEquiv a).toOrderHom j)]; rfl
    · rw [coprod.inr_desc, coprod.inr_desc_assoc]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext j
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom j) = 1
      rw [Fin.eq_zero ((stdSimplex.objEquiv a).toOrderHom j)]; rfl
  rw [hFac]
  have : IsIso eBdry.hom := Iso.isIso_hom eBdry
  infer_instance

/-- The topological cylinder `A ⊗ Δ[1]` for a cofibrant object `A` in
`spacesOverBaseModelCategory Y B`. -/
private def overTensorCylinder {Y : TopCat.{u}} (B : Set (Opens Y)) (A : Over Y)
    [letI := spacesOverBaseModelCategory Y B; IsCofibrant A] :
    letI := spacesOverBaseModelCategory Y B
    Cylinder A :=
  letI := spacesOverBaseEnrichedOrdinaryCategory Y
  letI := spacesOverBaseModelCategory Y B
  let T := spacesOverBaseSimplicialTensorCotensor Y
  let hComp := spacesOverBase_isModelCompatible Y B
  let d1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
  let d0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
  let proj : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
  { I := ((overTensorBifunctor Y).obj A).obj Δ[1]
    i₀ := (overTensorPointIso A).inv ≫ ((overTensorBifunctor Y).obj A).map d1
    i₁ := (overTensorPointIso A).inv ≫ ((overTensorBifunctor Y).obj A).map d0
    π := ((overTensorBifunctor Y).obj A).map proj ≫ (overTensorPointIso A).hom
    i₀_π := by
      rw [Category.assoc, ← Functor.map_comp_assoc,
        stdSimplex.isTerminalObj₀.hom_ext (d1 ≫ proj) (𝟙 Δ[0]),
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
    i₁_π := by
      rw [Category.assoc, ← Functor.map_comp_assoc,
        stdSimplex.isTerminalObj₀.hom_ext (d0 ≫ proj) (𝟙 Δ[0]),
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
    weakEquivalence_π := by
      have hAnod : anodyneExtensions d1 := anodyneExtensions_δ₁
      have hMonoD1 : Mono d1 :=
        (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences d1).1 hAnod |>.1
      have hTrivPP : trivialCofibrations (Over Y) (T.pushoutProduct (initial.to A) d1) :=
        hComp.2 (initial.to A) d1 inferInstance hMonoD1 (Or.inr hAnod)
      let P := Functor.PushoutObjObj.ofIsInitialLeft T.tensor (initial.to A) d1 initialIsInitial
      let Q := Functor.PushoutObjObj.ofHasPushout T.tensor (initial.to A) d1
      let ePQ := Q.isPushout.isoIsPushout _ _ P.isPushout
      let eArr : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
        Arrow.isoMk ePQ (Iso.refl _) (by
          simp only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id]
          apply Q.hom_ext <;> simp [ePQ])
      have hTrivMap : trivialCofibrations (Over Y) ((T.tensor.obj A).map d1) :=
        ((trivialCofibrations (Over Y)).arrow_mk_iso_iff eArr).1 hTrivPP
      have hWEd1 : WeakEquivalence (((overTensorBifunctor Y).obj A).map d1) :=
        (weakEquivalence_iff _).2 hTrivMap.2
      have hWEi₀ : WeakEquivalence ((overTensorPointIso A).inv ≫
          ((overTensorBifunctor Y).obj A).map d1) := inferInstance
      have hFac : ((overTensorPointIso A).inv ≫ ((overTensorBifunctor Y).obj A).map d1) ≫
          (((overTensorBifunctor Y).obj A).map proj ≫ (overTensorPointIso A).hom) = 𝟙 A := by
        rw [Category.assoc, ← Functor.map_comp_assoc,
          stdSimplex.isTerminalObj₀.hom_ext (d1 ≫ proj) (𝟙 Δ[0]),
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
      exact weakEquivalence_of_precomp_of_fac hFac }

/-- The topological cylinder `overTensorCylinder B A` is a good cylinder object whenever `A` is
cofibrant in `spacesOverBaseModelCategory Y B`. -/
private theorem isGood_overTensorCylinder {Y : TopCat.{u}} (B : Set (Opens Y)) (A : Over Y)
    [letI := spacesOverBaseModelCategory Y B; IsCofibrant A] :
    letI := spacesOverBaseModelCategory Y B
    (overTensorCylinder B A).IsGood := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory Y
  let _ := spacesOverBaseModelCategory Y B
  let T := spacesOverBaseSimplicialTensorCotensor Y
  let hComp := spacesOverBase_isModelCompatible Y B
  let d1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
  let d0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
  let j_bdry : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[1] := coprod.desc d1 d0
  have : Mono j_bdry := mono_coprod_δ₁_δ₀
  have hCof : Cofibration ((T.tensor.obj A).map j_bdry) :=
    T.cofibration_tensorParameter hComp.1 A j_bdry
  -- Compare `A ⨿ A` with `(T.tensor.obj A).obj (Δ[0] ⨿ Δ[0])` via `T.tensorHom.adj A`.
  let F := (overTensorBifunctor Y).obj A
  let adjA : F ⊣ (eHomFunctor SSet.{u} (Over Y)).obj (op A) := T.tensorHom.adj A
  let eCoprod : F.obj ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ≅ A ⨿ A :=
    { hom := (adjA.homEquiv _ _).symm
        (coprod.desc
          (adjA.homEquiv _ _ ((overTensorPointIso A).hom ≫ coprod.inl))
          (adjA.homEquiv _ _ ((overTensorPointIso A).hom ≫ coprod.inr)))
      inv := coprod.desc
        ((overTensorPointIso A).inv ≫ F.map coprod.inl)
        ((overTensorPointIso A).inv ≫ F.map coprod.inr)
      hom_inv_id := by
        apply (adjA.homEquiv _ _).injective
        rw [adjA.homEquiv_naturality_right, Equiv.apply_symm_apply]
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc, ← adjA.homEquiv_naturality_right, Category.assoc,
            coprod.inl_desc, Iso.hom_inv_id_assoc, ← adjA.homEquiv_naturality_left,
            Category.comp_id]
        · rw [coprod.inr_desc_assoc, ← adjA.homEquiv_naturality_right, Category.assoc,
            coprod.inr_desc, Iso.hom_inv_id_assoc, ← adjA.homEquiv_naturality_left,
            Category.comp_id]
      inv_hom_id := by
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc, Category.comp_id]
          have h1 : F.map coprod.inl ≫ (adjA.homEquiv _ _).symm
              (coprod.desc
                (adjA.homEquiv _ _ ((overTensorPointIso A).hom ≫ coprod.inl))
                (adjA.homEquiv _ _ ((overTensorPointIso A).hom ≫ coprod.inr))) =
              (overTensorPointIso A).hom ≫ coprod.inl := by
            apply (adjA.homEquiv _ _).injective
            rw [adjA.homEquiv_naturality_left, Equiv.apply_symm_apply, coprod.inl_desc]
          rw [Category.assoc, h1, Iso.inv_hom_id_assoc]
        · rw [coprod.inr_desc_assoc, Category.comp_id]
          have h1 : F.map coprod.inr ≫ (adjA.homEquiv _ _).symm
              (coprod.desc
                (adjA.homEquiv _ _ ((overTensorPointIso A).hom ≫ coprod.inl))
                (adjA.homEquiv _ _ ((overTensorPointIso A).hom ≫ coprod.inr))) =
              (overTensorPointIso A).hom ≫ coprod.inr := by
            apply (adjA.homEquiv _ _).injective
            rw [adjA.homEquiv_naturality_left, Equiv.apply_symm_apply, coprod.inr_desc]
          rw [Category.assoc, h1, Iso.inv_hom_id_assoc] }
  let eArr : Arrow.mk (F.map j_bdry) ≅ Arrow.mk (overTensorCylinder B A).i :=
    Arrow.isoMk eCoprod (eqToIso (rfl : F.obj Δ[1] = (overTensorCylinder B A).I)) (by
      let f_cyl : F.obj ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ (overTensorCylinder B A).I := F.map j_bdry
      change eCoprod.hom ≫ (overTensorCylinder B A).i = f_cyl ≫ 𝟙 (overTensorCylinder B A).I
      rw [Category.comp_id, ← Iso.eq_inv_comp]
      apply coprod.hom_ext
      · rw [Precylinder.inl_i]
        symm
        change coprod.inl ≫ eCoprod.inv ≫ F.map j_bdry = (overTensorCylinder B A).i₀
        rw [← Category.assoc, coprod.inl_desc, Category.assoc, ← F.map_comp, coprod.inl_desc]
        rfl
      · rw [Precylinder.inr_i]
        symm
        change coprod.inr ≫ eCoprod.inv ≫ F.map j_bdry = (overTensorCylinder B A).i₁
        rw [← Category.assoc, coprod.inr_desc, Category.assoc, ← F.map_comp, coprod.inr_desc]
        rfl)
  constructor
  exact (cofibration_iff _).2
    (((cofibrations (Over Y)).arrow_mk_iso_iff eArr).1 ((cofibration_iff _).1 hCof))

/-- A left homotopy relative to `overTensorCylinder B A` in `Over Y` pulls back along `p : X ⟶ Y`
to a simplicial homotopy on `relativeSingularSet · W` for every open `W ⊆ X`. -/
private theorem nonempty_simplicialHomotopy_pullbackOver_of_leftHomotopy
    {X Y : TopCat.{u}} (p : X ⟶ Y) (B : Set (Opens Y)) (W : Opens X)
    {A C : Over Y} [letI := spacesOverBaseModelCategory Y B; IsCofibrant A]
    {f g : A ⟶ C}
    (H : letI := spacesOverBaseModelCategory Y B; (overTensorCylinder B A).LeftHomotopy f g) :
    Nonempty (SSet.Homotopy
      (relativeSingularPostcomp ((pullbackOver p).map f) W)
      (relativeSingularPostcomp ((pullbackOver p).map g) W)) := by
  let _ := spacesOverBaseModelCategory Y B
  let H_top : C(A.left × StdSimplex ℝ (Fin 2), C.left) :=
    ((overTensorSimplexIso Y A ⦋1⦌).inv ≫ H.h).left.hom
  have hHbase : ∀ (a : A.left) (t : StdSimplex ℝ (Fin 2)), C.hom (H_top (a, t)) = A.hom a :=
    fun a t ↦ ConcreteCategory.congr_hom (Over.w ((overTensorSimplexIso Y A ⦋1⦌).inv ≫ H.h)) (a, t)
  have hH₀ : ∀ a : A.left, H_top (a, StdSimplex.single (0 : Fin 2)) = f.left a := by
    intro a
    have h0 := ConcreteCategory.congr_hom (congrArg Over.Hom.left H.h₀) a
    refine Eq.trans ?_ h0
    change H.h.left (OverTensor.ι A (Δ[1] : SSet.{u}) ⦋1⦌ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        (a, StdSimplex.single (0 : Fin 2))) =
      H.h.left (OverTensor.ι A (Δ[1] : SSet.{u}) ⦋0⦌
        ((stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        (a, StdSimplex.single (0 : Fin 1)))
    apply congrArg H.h.left
    have hMap : (StdSimplex.single (0 : Fin 1) : StdSimplex ℝ (Fin 1)).map
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom = StdSimplex.single (0 : Fin 2) := by
      apply StdSimplex.weights_inj.1; ext i
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]), Fin.sum_univ_one]
      fin_cases i <;> simp [StdSimplex.single, SimplexCategory.δ, Fin.succAbove]
    rw [← hMap]
    exact (OverTensor.ι_simplex A (Δ[1] : SSet.{u}) (SimplexCategory.δ (1 : Fin 2))
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) a (StdSimplex.single (0 : Fin 1))).symm
  have hH₁ : ∀ a : A.left, H_top (a, StdSimplex.single (1 : Fin 2)) = g.left a := by
    intro a
    have h1 := ConcreteCategory.congr_hom (congrArg Over.Hom.left H.h₁) a
    refine Eq.trans ?_ h1
    change H.h.left (OverTensor.ι A (Δ[1] : SSet.{u}) ⦋1⦌ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        (a, StdSimplex.single (1 : Fin 2))) =
      H.h.left (OverTensor.ι A (Δ[1] : SSet.{u}) ⦋0⦌
        ((stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        (a, StdSimplex.single (0 : Fin 1)))
    apply congrArg H.h.left
    have hMap : (StdSimplex.single (0 : Fin 1) : StdSimplex ℝ (Fin 1)).map
        (SimplexCategory.δ (0 : Fin 2)).toOrderHom = StdSimplex.single (1 : Fin 2) := by
      apply StdSimplex.weights_inj.1; ext i
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]), Fin.sum_univ_one]
      fin_cases i <;> simp [StdSimplex.single, SimplexCategory.δ, Fin.succAbove]
    rw [← hMap]
    exact (OverTensor.ι_simplex A (Δ[1] : SSet.{u}) (SimplexCategory.δ (0 : Fin 2))
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) a (StdSimplex.single (0 : Fin 1))).symm
  let H_sset : relativeSingularSet ((pullbackOver p).obj A) W ⊗ (Δ[1] : SSet.{u}) ⟶
      relativeSingularSet ((pullbackOver p).obj C) W :=
    { app d := ↾fun sβ ↦
        ⟨⟨fun z ↦ (⟨(H_top (pullbackOverFst p A (sβ.1.1 z),
              z.2.map (stdSimplex.objEquiv sβ.2).toOrderHom),
              pullbackOverSnd p A (sβ.1.1 z)),
            (hHbase _ _).trans (pullbackOver_eq p A (sβ.1.1 z))⟩ : pullbackOverSpace p C),
          Continuous.subtype_mk
            ((H_top.continuous.comp
              (((pullbackOverFst p A).continuous.comp sβ.1.1.continuous).prodMk
                ((StdSimplex.continuous_map ℝ (stdSimplex.objEquiv sβ.2).toOrderHom).comp
                  continuous_snd))).prodMk
              ((pullbackOverSnd p A).continuous.comp sβ.1.1.continuous)) _⟩,
          fun z ↦ sβ.1.2 z⟩
      naturality {d e} k := by
        rcases d with ⟨d⟩; rcases e with ⟨e⟩; rcases k with ⟨k⟩
        apply ConcreteCategory.hom_ext; rintro ⟨s, β⟩
        apply Subtype.ext; ext ⟨u, w⟩
        apply pullbackOver_ext p C
        · change H_top (pullbackOverFst p A (s.1 (u, w.map k.toOrderHom)),
              w.map ((stdSimplex.objEquiv β).toOrderHom ∘ k.toOrderHom)) =
            H_top (pullbackOverFst p A (s.1 (u, w.map k.toOrderHom)),
              (w.map k.toOrderHom).map (stdSimplex.objEquiv β).toOrderHom)
          rw [StdSimplex.map_map]; rfl
        · rfl }
  refine ⟨{
    h := H_sset
    h₀ := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext ⟨u, w⟩
      apply pullbackOver_ext p C
      · change H_top (pullbackOverFst p A (s.1 (u, w)),
            w.map (fun _ ↦ (0 : Fin 2))) = f.left (pullbackOverFst p A (s.1 (u, w)))
        have h0 : w.map (fun _ ↦ (0 : Fin 2)) = StdSimplex.single (0 : Fin 2) := by
          apply StdSimplex.weights_inj.1; ext i
          rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
            Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
          fin_cases i
          · simp [StdSimplex.single]
          · simp [StdSimplex.single]
        rw [h0, hH₀]
      · rfl
    h₁ := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext ⟨u, w⟩
      apply pullbackOver_ext p C
      · change H_top (pullbackOverFst p A (s.1 (u, w)),
            w.map (fun _ ↦ (1 : Fin 2))) = g.left (pullbackOverFst p A (s.1 (u, w)))
        have h1 : w.map (fun _ ↦ (1 : Fin 2)) = StdSimplex.single (1 : Fin 2) := by
          apply StdSimplex.weights_inj.1; ext i
          rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
            Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
          fin_cases i
          · simp [StdSimplex.single]
          · simp [StdSimplex.single]
        rw [h1, hH₁]
      · rfl
    rel := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
      exact x.2.elim }⟩

/-- Pullback along any continuous `p : X ⟶ Y` preserves weak equivalences between cofibrant
objects of `spacesOverBaseModelCategory Y B_Y`. -/
theorem weakEquivalence_pullbackOver_map_of_cofibrant
    {X Y : TopCat.{u}} (p : X ⟶ Y) (B_X : Set (Opens X)) (B_Y : Set (Opens Y))
    {A C : Over Y}
    [letI := spacesOverBaseModelCategory Y B_Y; IsCofibrant A]
    [letI := spacesOverBaseModelCategory Y B_Y; IsCofibrant C]
    (f : A ⟶ C)
    [letI := spacesOverBaseModelCategory Y B_Y; WeakEquivalence f] :
    letI := spacesOverBaseModelCategory X B_X
    WeakEquivalence ((pullbackOver p).map f) := by
  have hWhitehead : ∃ (g : C ⟶ A),
      Nonempty (letI := spacesOverBaseModelCategory Y B_Y;
        (overTensorCylinder B_Y A).LeftHomotopy (f ≫ g) (𝟙 A)) ∧
      Nonempty (letI := spacesOverBaseModelCategory Y B_Y;
        (overTensorCylinder B_Y C).LeftHomotopy (g ≫ f) (𝟙 C)) := by
    let _ := spacesOverBaseModelCategory Y B_Y
    have : IsFibrant A := isFibrant_spacesOverBaseModelCategory Y B_Y A
    have : IsFibrant C := isFibrant_spacesOverBaseModelCategory Y B_Y C
    have : (overTensorCylinder B_Y A).IsGood := isGood_overTensorCylinder B_Y A
    have : (overTensorCylinder B_Y C).IsGood := isGood_overTensorCylinder B_Y C
    obtain ⟨g, h₁, h₂⟩ := RightHomotopyClass.whitehead f
    exact ⟨g, ⟨h₁.leftHomotopy (overTensorCylinder B_Y A)⟩,
      ⟨h₂.leftHomotopy (overTensorCylinder B_Y C)⟩⟩
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hWhitehead
  let _ := spacesOverBaseModelCategory X B_X
  rw [weakEquivalence_iff, spacesOverBaseModelCategory_weakEquivalences]
  intro W
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  refine ⟨relativeSingularPostcomp ((pullbackOver p).map g) W.1, ?_, ?_⟩
  · have h1 := nonempty_simplicialHomotopy_pullbackOver_of_leftHomotopy p B_Y W.1 H₁
    have hComp : relativeSingularPostcomp ((pullbackOver p).map f) W.1 ≫
        relativeSingularPostcomp ((pullbackOver p).map g) W.1 =
        relativeSingularPostcomp ((pullbackOver p).map (f ≫ g)) W.1 := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext z; apply pullbackOver_ext p A <;> rfl
    have hId : relativeSingularPostcomp ((pullbackOver p).map (𝟙 A)) W.1 =
        𝟙 (relativeSingularSet ((pullbackOver p).obj A) W.1) := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext z; apply pullbackOver_ext p A <;> rfl
    rwa [hComp, ← hId]
  · have h2 := nonempty_simplicialHomotopy_pullbackOver_of_leftHomotopy p B_Y W.1 H₂
    have hComp : relativeSingularPostcomp ((pullbackOver p).map g) W.1 ≫
        relativeSingularPostcomp ((pullbackOver p).map f) W.1 =
        relativeSingularPostcomp ((pullbackOver p).map (g ≫ f)) W.1 := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext z; apply pullbackOver_ext p C <;> rfl
    have hId : relativeSingularPostcomp ((pullbackOver p).map (𝟙 C)) W.1 =
        𝟙 (relativeSingularSet ((pullbackOver p).obj C) W.1) := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext z; apply pullbackOver_ext p C <;> rfl
    rwa [hComp, ← hId]

/-- Homotopy invariance of `baseChangeComparison p`: if `α : F ⟶ G` is a weak equivalence between
projectively cofibrant simplicial presheaves on `paracompactOpens Y`, then
`baseChangeComparison p F`
is a weak equivalence in `Over X` iff `baseChangeComparison p G` is. -/
theorem isWeakEquivalence_baseChangeComparison_iff_of_weakEquivalence
    {X Y : TopCat.{u}} (p : X ⟶ Y)
    {F G : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}}
    [letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; IsCofibrant F]
    [letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; IsCofibrant G]
    (α : F ⟶ G)
    [letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; WeakEquivalence α] :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    WeakEquivalence (baseChangeComparison p F) ↔ WeakEquivalence (baseChangeComparison p G) := by
  -- Left leg `|q^* α|_X` is a weak equivalence in `Over X`.
  have hLeft :
      letI := spacesOverBaseModelCategory X (paracompactOpens X)
      WeakEquivalence
        ((relativeRealizationFunctor X (paracompactOpens X)).map ((pullbackPresheaf p).map α)) := by
    let _ := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ
    let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    let _ := spacesOverBaseEnrichedOrdinaryCategory X
    let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    let _ := spacesOverBaseModelCategory X (paracompactOpens X)
    have hQ1 := pullbackPresheaf_isQuillenAdjunction p
    have hQ2 := relativeRealization_isQuillenAdjunction X (paracompactOpens X)
    have : IsCofibrant ((pullbackPresheaf p).obj F) := hQ1.isCofibrant_obj F
    have : IsCofibrant ((pullbackPresheaf p).obj G) := hQ1.isCofibrant_obj G
    have : WeakEquivalence ((pullbackPresheaf p).map α) :=
      hQ1.map_weakEquivalence_of_cofibrant α
    exact hQ2.map_weakEquivalence_of_cofibrant ((pullbackPresheaf p).map α)
  -- Right leg `(|α|_Y) ×_Y X` is a weak equivalence in `Over X`.
  have hRight :
      letI := spacesOverBaseModelCategory X (paracompactOpens X)
      WeakEquivalence
        ((pullbackOver p).map ((relativeRealizationFunctor Y (paracompactOpens Y)).map α)) := by
    have hY :
        letI := spacesOverBaseModelCategory Y (paracompactOpens Y)
        IsCofibrant ((relativeRealizationFunctor Y (paracompactOpens Y)).obj F) ∧
        IsCofibrant ((relativeRealizationFunctor Y (paracompactOpens Y)).obj G) ∧
        WeakEquivalence ((relativeRealizationFunctor Y (paracompactOpens Y)).map α) := by
      let _ := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ
      let _ := spacesOverBaseEnrichedOrdinaryCategory Y
      let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
      let _ := spacesOverBaseModelCategory Y (paracompactOpens Y)
      have hQY := relativeRealization_isQuillenAdjunction Y (paracompactOpens Y)
      exact ⟨hQY.isCofibrant_obj F, hQY.isCofibrant_obj G,
        hQY.map_weakEquivalence_of_cofibrant α⟩
    have := hY.1; have := hY.2.1; have := hY.2.2
    exact weakEquivalence_pullbackOver_map_of_cofibrant p (paracompactOpens X) (paracompactOpens Y)
      ((relativeRealizationFunctor Y (paracompactOpens Y)).map α)
  -- Conclude by naturality and 2-out-of-3 in `spacesOverBaseModelCategory X (paracompactOpens X)`.
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  have hNat := baseChangeComparison_naturality p α
  constructor
  · intro hF
    have hComp : WeakEquivalence
        ((relativeRealizationFunctor X (paracompactOpens X)).map ((pullbackPresheaf p).map α) ≫
          baseChangeComparison p G) := by
      rw [hNat]; infer_instance
    exact weakEquivalence_of_precomp
      ((relativeRealizationFunctor X (paracompactOpens X)).map ((pullbackPresheaf p).map α))
      (baseChangeComparison p G)
  · intro hG
    have hComp : WeakEquivalence
        (baseChangeComparison p F ≫
          (pullbackOver p).map ((relativeRealizationFunctor Y (paracompactOpens Y)).map α)) := by
      rw [← hNat]; infer_instance
    exact weakEquivalence_of_postcomp (baseChangeComparison p F)
      ((pullbackOver p).map ((relativeRealizationFunctor Y (paracompactOpens Y)).map α))

/-! #### Cone attachment at `⊥` and reduction to HTT Lemma 7.1.4.1 -/

/-- Relative singular set over the empty open set `⊥` is terminal in `SSet`. -/
private def isTerminal_relativeSingularSet_bot {Z : TopCat.{u}} (A : Over Z) :
    IsTerminal (relativeSingularSet A ⊥) :=
  IsTerminal.ofUniqueHom
    (fun K ↦
      { app d := ↾fun _ ↦
          ⟨⟨fun z ↦ False.elim z.1.2,
              continuous_def.2 fun _ _ ↦ by
                convert isOpen_empty; ext z; exact False.elim z.1.2⟩,
            fun z ↦ False.elim z.1.2⟩
        naturality {d e} k := by
          apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext z
          exact False.elim z.1.2 })
    (fun K m ↦ by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
      apply Subtype.ext; ext z
      exact False.elim z.1.2)

/-- The relative geometric realization of `(evaluationLeftAdjoint SSet (op ⊥)).obj K` is initial
in `Over Y` (since `Sing_Y(-, ⊥)` is terminal). -/
private def isInitial_realization_evalBot {Y : TopCat.{u}} (K : SSet.{u}) :
    IsInitial ((relativeRealizationFunctor Y (paracompactOpens Y)).obj
      ((evaluationLeftAdjoint SSet.{u}
        (op (⟨⊥, empty_mem_paracompactOpenBasis⟩ : paracompactOpens Y))).obj K)) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory Y
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens Y)
  let botY : paracompactOpens Y := ⟨⊥, empty_mem_paracompactOpenBasis⟩
  let adj := (evaluationAdjunctionRight SSet.{u} (op botY)).comp
    (relativeRealizationAdjunction Y (paracompactOpens Y))
  refine IsInitial.ofUniqueHom
    (fun Z ↦ (adj.homEquiv K Z).symm
      ((isTerminal_relativeSingularSet_bot Z).from K : K ⟶ _))
    (fun Z m ↦ by
      apply (adj.homEquiv K Z).injective
      have hR : (adj.homEquiv K Z) ((adj.homEquiv K Z).symm
          ((isTerminal_relativeSingularSet_bot Z).from K : K ⟶ _)) =
          ((isTerminal_relativeSingularSet_bot Z).from K : K ⟶ _) :=
        Equiv.apply_symm_apply _ _
      exact ((isTerminal_relativeSingularSet_bot Z).hom_ext _ _).trans hR.symm)

/-- The pullback-realization `|q^* ((evaluationLeftAdjoint SSet (op ⊥)).obj K)|_X` is initial in
`Over X` (since `p⁻¹(⊥) = ⊥` and `Sing_X(-, ⊥)` is terminal). -/
private def isInitial_pullbackRealization_evalBot {X Y : TopCat.{u}} (p : X ⟶ Y) (K : SSet.{u}) :
    IsInitial ((relativeRealizationFunctor X (paracompactOpens X)).obj
      ((pullbackPresheaf p).obj
        ((evaluationLeftAdjoint SSet.{u}
        (op (⟨⊥, empty_mem_paracompactOpenBasis⟩ : paracompactOpens Y))).obj K))) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let botY : paracompactOpens Y := ⟨⊥, empty_mem_paracompactOpenBasis⟩
  let adj := (evaluationAdjunctionRight SSet.{u} (op botY)).comp
    ((pullbackPresheafAdjunction p).comp (relativeRealizationAdjunction X (paracompactOpens X)))
  have hTerm (Z : Over X) : IsTerminal (relativeSingularSet Z (openFσPreimage p botY).1) := by
    rw [openFσPreimage_bot p]
    exact isTerminal_relativeSingularSet_bot Z
  refine IsInitial.ofUniqueHom
    (fun Z ↦ (adj.homEquiv K Z).symm ((hTerm Z).from K : K ⟶ _))
    (fun Z m ↦ by
      apply (adj.homEquiv K Z).injective
      have hR : (adj.homEquiv K Z) ((adj.homEquiv K Z).symm ((hTerm Z).from K : K ⟶ _)) =
          ((hTerm Z).from K : K ⟶ _) :=
        Equiv.apply_symm_apply _ _
      exact ((hTerm Z).hom_ext _ _).trans hR.symm)

/-- Evaluating `(evaluationLeftAdjoint SSet (op botY)).obj K` at `op botY` recovers `K`, via the
adjunction unit. -/
private theorem isIso_evaluationAdjunctionRight_unit_app_bot {Y : TopCat.{u}} (K : SSet.{u}) :
    IsIso ((evaluationAdjunctionRight SSet.{u}
      (op (⟨⊥, empty_mem_paracompactOpenBasis⟩ : paracompactOpens Y))).unit.app K) := by
  let botY : paracompactOpens Y := ⟨⊥, empty_mem_paracompactOpenBasis⟩
  let u := (evaluationAdjunctionRight SSet.{u} (op botY)).unit.app K
  let inv : (((evaluationLeftAdjoint SSet.{u} (op botY)).obj K).obj (op botY)) ⟶ K :=
    Sigma.desc fun _ ↦ 𝟙 K
  refine ⟨inv, ?_, ?_⟩
  · change Sigma.ι (fun _ : op botY ⟶ op botY ↦ K) (𝟙 (op botY)) ≫ inv = 𝟙 K
    exact Sigma.ι_comp_desc _ _
  · apply colimit.hom_ext
    intro j
    have hj : j.as = 𝟙 (op botY) := Subsingleton.elim _ _
    change Sigma.ι (fun _ : op botY ⟶ op botY ↦ K) j.as ≫ inv ≫ u =
      Sigma.ι (fun _ : op botY ⟶ op botY ↦ K) j.as ≫ 𝟙 _
    rw [hj, Category.comp_id, ← Category.assoc, Sigma.ι_comp_desc, Category.id_comp]
    rfl

private theorem isIso_inr_of_isPushout_of_isIso_top {C : Type*} [Category C]
    {P A B D : C} {f : P ⟶ A} {g : P ⟶ B} {inl : A ⟶ D} {inr : B ⟶ D}
    (h : IsPushout f g inl inr) [IsIso f] : IsIso inr := by
  refine ⟨h.desc (inv f ≫ g) (𝟙 B) (by simp), by simp, ?_⟩
  apply h.hom_ext
  · rw [h.inl_desc_assoc, Category.assoc, ← h.w, IsIso.inv_hom_id_assoc, Category.comp_id]
  · simp

/-- Given any projectively cofibrant `F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}`, there exists a
projective
cofibration `j : F ⟶ F_cone` such that `F_cone` is projectively cofibrant, `F_cone.obj (op ⊥)` is
weakly contractible, and both `|j|_Y` and `|q^* j|_X` are isomorphisms. -/
private theorem exists_botContractible_replacement {X Y : TopCat.{u}} (p : X ⟶ Y)
    (F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u})
    [letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; IsCofibrant F] :
    ∃ (F_cone : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) (j : F ⟶ F_cone),
      (letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; IsCofibrant F_cone) ∧
      IsWeaklyContractible
        (F_cone.obj (op (⟨⊥, empty_mem_paracompactOpenBasis⟩ : paracompactOpens Y))) ∧
      IsIso ((relativeRealizationFunctor Y (paracompactOpens Y)).map j) ∧
      IsIso ((relativeRealizationFunctor X (paracompactOpens X)).map
        ((pullbackPresheaf p).map j)) := by
  let botY : paracompactOpens Y := ⟨⊥, empty_mem_paracompactOpenBasis⟩
  -- Factor `F(⊥) ⟶ Δ[0]` in `kanQuillenModelCategory` as a cofibration followed by a trivial fibration.
  have hFac : ∃ (C : SSet.{u}) (i : F.obj (op botY) ⟶ C),
      (letI := kanQuillenModelCategory.{u}; Cofibration i) ∧ IsWeaklyContractible C := by
    let _ := kanQuillenModelCategory.{u}
    let d := MorphismProperty.factorizationData (cofibrations SSet.{u}) (trivialFibrations SSet.{u})
      (stdSimplex.isTerminalObj₀.from (F.obj (op botY)))
    have hWE : simplicialGeometricWeakEquivalences d.p :=
      (weakEquivalence_iff d.p).1 inferInstance
    have hWC0 : IsWeaklyContractible (Δ[0] : SSet.{u}) := by
      rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map]
      have hId : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId, toKanHomotopyCategory.map_id]
      infer_instance
    have hWCC : IsWeaklyContractible d.Z :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hWE).2 hWC0
    exact ⟨d.Z, d.i, inferInstance, hWCC⟩
  obtain ⟨C, i, hiCof, hWCC⟩ := hFac
  let evL := evaluationLeftAdjoint SSet.{u} (op botY)
  let evAdj := evaluationAdjunctionRight SSet.{u} (op botY)
  let F_cone : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u} := pushout (evL.map i) (evAdj.counit.app F)
  let j : F ⟶ F_cone := pushout.inr (evL.map i) (evAdj.counit.app F)
  -- 1. `F_cone` is projectively cofibrant because `evL.map i` (and hence its pushout `j`) is a
  -- projective cofibration.
  have hCofCone :
      letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ
      IsCofibrant F_cone := by
    let _ := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ
    have hEvCof : Cofibration (evL.map i) := by
      rw [cofibration_iff, ← trivialFibrations_llp]
      intro A B q hq
      rw [evAdj.hasLiftingProperty_iff]
      rw [trivialFibrations, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
        projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hq
      let _ := kanQuillenModelCategory.{u}
      have hTrivQ : trivialFibrations SSet.{u} (q.app (op botY)) :=
        ⟨hq.1 (op botY), hq.2 (op botY)⟩
      have hCofI : cofibrations SSet.{u} i := (cofibration_iff i).1 hiCof
      rw [← trivialFibrations_llp] at hCofI
      exact hCofI (q.app (op botY)) hTrivQ
    have hjCof : Cofibration j :=
      (cofibration_iff j).2 ((cofibrations _).of_isPushout (IsPushout.of_hasPushout _ _).flip
        ((cofibration_iff _).1 hEvCof))
    exact isCofibrant_of_cofibration j
  -- 2. `F_cone.obj (op botY) ≅ C`, hence is weakly contractible.
  have hWCBot : IsWeaklyContractible (F_cone.obj (op botY)) := by
    let ev := (evaluation (paracompactOpens Y)ᵒᵖ SSet.{u}).obj (op botY)
    have hPush : IsPushout (ev.map (evL.map i)) (ev.map (evAdj.counit.app F))
        (ev.map (pushout.inl _ _)) (ev.map j) :=
      (IsPushout.of_hasPushout (evL.map i) (evAdj.counit.app F)).map ev
    have hUnitIso : IsIso (evAdj.unit.app (F.obj (op botY))) :=
      isIso_evaluationAdjunctionRight_unit_app_bot (F.obj (op botY))
    have hTri : evAdj.unit.app (F.obj (op botY)) ≫ ev.map (evAdj.counit.app F) = 𝟙 _ :=
      evAdj.right_triangle_components F
    have hCounitIso : IsIso (ev.map (evAdj.counit.app F)) := by
      have : IsIso (evAdj.unit.app (F.obj (op botY)) ≫ ev.map (evAdj.counit.app F)) := by
        rw [hTri]; infer_instance
      exact IsIso.of_isIso_comp_left (evAdj.unit.app (F.obj (op botY)))
        (ev.map (evAdj.counit.app F))
    have hInlIso : IsIso (ev.map (pushout.inl (evL.map i) (evAdj.counit.app F))) :=
      isIso_inr_of_isPushout_of_isIso_top hPush.flip
    have hUnitCIso : IsIso (evAdj.unit.app C) := isIso_evaluationAdjunctionRight_unit_app_bot C
    let eC : C ≅ F_cone.obj (op botY) :=
      asIso (evAdj.unit.app C) ≪≫
        asIso (ev.map (pushout.inl (evL.map i) (evAdj.counit.app F)))
    have hWEC : simplicialGeometricWeakEquivalences eC.hom := by
      rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
      infer_instance
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hWEC).1 hWCC
  -- 3. `|j|_Y` is an isomorphism (pushout of a morphism between two initial objects in `Over Y`).
  have hIsoY : IsIso ((relativeRealizationFunctor Y (paracompactOpens Y)).map j) := by
    let L := relativeRealizationFunctor Y (paracompactOpens Y)
    have : PreservesColimits L := relativeRealization_preservesColimits Y (paracompactOpens Y)
    have hPush := (IsPushout.of_hasPushout (evL.map i) (evAdj.counit.app F)).map L
    have hTopIso : IsIso (L.map (evL.map i)) :=
      isIso_of_isInitial (isInitial_realization_evalBot (F.obj (op botY)))
        (isInitial_realization_evalBot C) _
    exact isIso_inr_of_isPushout_of_isIso_top hPush
  -- 4. `|q^* j|_X` is an isomorphism (pushout of a morphism between two initial objects in `Over X`).
  have hIsoX :
      IsIso ((relativeRealizationFunctor X (paracompactOpens X)).map
        ((pullbackPresheaf p).map j)) := by
    let L := pullbackPresheaf p ⋙ relativeRealizationFunctor X (paracompactOpens X)
    let _ := spacesOverBaseEnrichedOrdinaryCategory X
    let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    have : L.IsLeftAdjoint :=
      ((pullbackPresheafAdjunction p).comp
        (relativeRealizationAdjunction X (paracompactOpens X))).isLeftAdjoint
    have hPush := (IsPushout.of_hasPushout (evL.map i) (evAdj.counit.app F)).map L
    have hTopIso : IsIso (L.map (evL.map i)) :=
      isIso_of_isInitial (isInitial_pullbackRealization_evalBot p (F.obj (op botY)))
        (isInitial_pullbackRealization_evalBot p C) _
    exact isIso_inr_of_isPushout_of_isIso_top hPush
  exact ⟨F_cone, j, hCofCone, hWCBot, hIsoY, hIsoX⟩

/-- Any `CellularOrderedSimplexModel F` on `paracompactOpens Y` with support assignment `U` is
canonically isomorphic to `cellularPresheafOfSupport U hAnti`. -/
private def cellularModelIsoOfSupport {Y : TopCat.{u}}
    {F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}} (M : CellularOrderedSimplexModel F)
    (U : Finset M.V → paracompactOpens Y)
    (hU : ∀ V₀ : Finset M.V, ∀ U' : paracompactOpens Y,
      U' ≤ U V₀ ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (M.ι.app (op U')))
    (hAnti : ∀ {V₀ V₁ : Finset M.V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀) :
    M.F' ≅ cellularPresheafOfSupport U hAnti := by
  -- For any `U'` and `x : (orderedSimplex M.V).obj d`, `x ∈ range (M.ι.app (op U'))` iff
  -- `U' ≤ U (orderedSimplexVertices x)`.
  have hMem : ∀ (U' : paracompactOpens Y) (d : SimplexCategory)
      (x : (orderedSimplex M.V).obj (op d)),
      x ∈ (Subcomplex.range (M.ι.app (op U'))).obj (op d) ↔ U' ≤ U (orderedSimplexVertices x) := by
    intro U' d x
    constructor
    · rintro ⟨a, ha⟩
      rw [hU (orderedSimplexVertices x) U']
      -- Every simplex `y ∈ orderedSubSimplex (orderedSimplexVertices x)` factors through `x` via
      -- an order-preserving map `k : m ⟶ d`, hence lies in `Subcomplex.range (M.ι.app (op U'))`.
      rintro ⟨m⟩ y hy
      have hEx : ∀ j : Fin (m.len + 1), ∃ i : Fin (d.len + 1),
          orderedSimplexEquiv d x i = orderedSimplexEquiv m y j := by
        intro j
        have hv : orderedSimplexEquiv m y j ∈ orderedSimplexVertices x := hy j
        dsimp only [orderedSimplexVertices] at hv
        rw [Finset.mem_image] at hv
        rcases hv with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      -- Choose the smallest index `i` hitting each `orderedSimplexEquiv m y j`; since both maps
      -- are monotone, this choice is monotone!
      classical
      let kFun : Fin (m.len + 1) → Fin (d.len + 1) := fun j ↦
        (Finset.univ.filter (fun i : Fin (d.len + 1) ↦
          orderedSimplexEquiv d x i = orderedSimplexEquiv m y j)).min'
          (by obtain ⟨i, hi⟩ := hEx j; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
      have hkVal : ∀ j, orderedSimplexEquiv d x (kFun j) = orderedSimplexEquiv m y j := fun j ↦
        (Finset.mem_filter.1 (Finset.min'_mem
          (Finset.univ.filter (fun i : Fin (d.len + 1) ↦
            orderedSimplexEquiv d x i = orderedSimplexEquiv m y j)) _)).2
      have hkMono : Monotone kFun := by
        intro j₁ j₂ hj
        by_contra hlt
        push Not at hlt
        have hle1 : orderedSimplexEquiv m y j₁ ≤ orderedSimplexEquiv m y j₂ :=
          (orderedSimplexEquiv m y).monotone hj
        have hle2 : orderedSimplexEquiv d x (kFun j₂) ≤ orderedSimplexEquiv d x (kFun j₁) :=
          (orderedSimplexEquiv d x).monotone (le_of_lt hlt)
        rw [hkVal j₁, hkVal j₂] at hle2
        have heq : orderedSimplexEquiv d x (kFun j₂) = orderedSimplexEquiv m y j₁ :=
          (hkVal j₂).trans (le_antisymm hle2 hle1)
        have hMem1 : kFun j₂ ∈ Finset.univ.filter (fun i : Fin (d.len + 1) ↦
            orderedSimplexEquiv d x i = orderedSimplexEquiv m y j₁) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩
        exact not_le_of_gt hlt (Finset.min'_le _ _ hMem1)
      let k : m ⟶ d := SimplexCategory.Hom.mk ⟨kFun, hkMono⟩
      refine ⟨(M.F'.obj (op U')).map k.op a, ?_⟩
      have hNat := (M.ι.app (op U')).naturality_apply k.op a
      rw [hNat, ha]
      apply (orderedSimplexEquiv m).injective
      ext j
      exact hkVal j
    · intro hle
      have hSub := (hU (orderedSimplexVertices x) U').1 hle
      exact hSub (op d) (fun j ↦ by
        dsimp only [orderedSimplexVertices]
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
  -- Build the isomorphism `M.F' ≅ cellularPresheafOfSupport U hAnti` using `Mono M.ι`.
  have hInj : ∀ (U' : paracompactOpens Y) (d : SimplexCategoryᵒᵖ),
      Function.Injective ((M.ι.app (op U')).app d) := fun U' d ↦ by
    have : Mono (M.ι.app (op U')) := (NatTrans.mono_iff_mono_app M.ι).1 inferInstance (op U')
    exact (mono_iff_injective ((M.ι.app (op U')).app d)).1 inferInstance
  exact
    { hom :=
        { app U' :=
            { app d := ↾fun a ↦
                ⟨((M.ι.app U').app d) a, (hMem U'.unop d.unop _).1 ⟨a, rfl⟩⟩
              naturality {d e} k := by
                apply ConcreteCategory.hom_ext; intro a; apply Subtype.ext
                exact (M.ι.app U').naturality_apply k a }
          naturality {U₁ U₂} h := by
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
            apply Subtype.ext
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.ι.naturality h) d) a }
      inv :=
        { app U' :=
            { app d := ↾fun σ ↦ ((hMem U'.unop d.unop σ.1).2 σ.2).choose
              naturality {d e} k := by
                apply ConcreteCategory.hom_ext; intro σ
                apply hInj U'.unop e
                have h1 := ((hMem U'.unop e.unop ((orderedSimplex M.V).map k σ.1)).2
                  (σ.2.trans (hAnti (by
                    intro v hv
                    dsimp only [orderedSimplexVertices] at hv ⊢
                    rw [Finset.mem_image] at hv ⊢
                    rcases hv with ⟨j, _, rfl⟩
                    exact ⟨k.unop.toOrderHom j, Finset.mem_univ _, rfl⟩)))).choose_spec
                have h2 := (M.ι.app U').naturality_apply k
                  ((hMem U'.unop d.unop σ.1).2 σ.2).choose
                rw [((hMem U'.unop d.unop σ.1).2 σ.2).choose_spec] at h2
                exact h1.trans h2.symm }
          naturality {U₁ U₂} h := by
            rcases U₁ with ⟨U₁⟩; rcases U₂ with ⟨U₂⟩
            apply NatTrans.ext; funext d; rcases d with ⟨d⟩
            apply ConcreteCategory.hom_ext; intro σ
            apply hInj U₂ (op d)
            have h1 := ((hMem U₂ d σ.1).2 ((leOfHom h.unop).trans σ.2)).choose_spec
            have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (M.ι.naturality h) (op d))
              ((hMem U₁ d σ.1).2 σ.2).choose
            have h2' : ((M.ι.app (op U₂)).app (op d))
                (((M.F'.map h).app (op d)) ((hMem U₁ d σ.1).2 σ.2).choose) =
                ((M.ι.app (op U₁)).app (op d)) ((hMem U₁ d σ.1).2 σ.2).choose := h2
            rw [((hMem U₁ d σ.1).2 σ.2).choose_spec] at h2'
            exact h1.trans h2'.symm }
      hom_inv_id := by
        apply NatTrans.ext; funext U'; apply NatTrans.ext; funext d
        apply ConcreteCategory.hom_ext; intro a
        apply hInj U'.unop d
        exact ((hMem U'.unop d.unop (((M.ι.app U').app d) a)).2
          ((hMem U'.unop d.unop _).1 ⟨a, rfl⟩)).choose_spec
      inv_hom_id := by
        apply NatTrans.ext; funext U'; apply NatTrans.ext; funext d
        apply ConcreteCategory.hom_ext; intro σ
        apply Subtype.ext
        exact ((hMem U'.unop d.unop σ.1).2 σ.2).choose_spec }

/-- **HTT Proposition 7.1.5.1** (April 9, 2017, PDF pp. 722–725, printed pp. 704–707):
Let `p : X ⟶ Y` be a continuous map between paracompact Hausdorff topological spaces, and let
`F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}` be a projectively cofibrant simplicial presheaf on the basis
of open `F_σ` subsets of `Y`. Then the lax-commutativity comparison morphism
`baseChangeComparison p F : |q^* F|_X ⟶ |F|_Y ×_Y X` is a weak equivalence in
`spacesOverBaseModelCategory X (paracompactOpens X)`. -/
theorem isWeakEquivalence_baseChangeComparison
    {X Y : TopCat.{u}} [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    (p : X ⟶ Y) (F : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u})
    [letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; IsCofibrant F] :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    WeakEquivalence (baseChangeComparison p F) := by
  -- Step 1: Attach a contractible cone at `⊥` without changing `|F|_Y` or `|q^* F|_X`.
  obtain ⟨F_cone, j, hCofCone, hWCBot, hIsoY, hIsoX⟩ := exists_botContractible_replacement p F
  suffices hCone :
      letI := spacesOverBaseModelCategory X (paracompactOpens X)
      WeakEquivalence (baseChangeComparison p F_cone) by
    let _ := spacesOverBaseModelCategory X (paracompactOpens X)
    have hNat := baseChangeComparison_naturality p j
    have : IsIso ((pullbackOver p).map
        ((relativeRealizationFunctor Y (paracompactOpens Y)).map j)) :=
      inferInstance
    have hComp : WeakEquivalence
        (baseChangeComparison p F ≫
          (pullbackOver p).map ((relativeRealizationFunctor Y (paracompactOpens Y)).map j)) := by
      rw [← hNat]; infer_instance
    exact weakEquivalence_of_postcomp (baseChangeComparison p F)
      ((pullbackOver p).map ((relativeRealizationFunctor Y (paracompactOpens Y)).map j))
  -- Step 2: Equip `paracompactOpens Y` with local `OrderBot`/`OrderTop` and apply
  -- HTT Lemma 7.1.4.1.
  let : OrderBot (paracompactOpens Y) :=
    { bot := ⟨⊥, empty_mem_paracompactOpenBasis⟩
      bot_le := fun _ _ h ↦ False.elim h }
  let : OrderTop (paracompactOpens Y) :=
    { top := ⟨⊤, univ_mem_paracompactOpenBasis⟩
      le_top := fun _ _ _ ↦ trivial }
  obtain ⟨M, hUEx⟩ := exists_cellularOrderedSimplexModel_of_orderTop F_cone hWCBot
  let U : Finset M.V → paracompactOpens Y := fun V₀ ↦ (hUEx V₀).choose
  have hU : ∀ V₀ : Finset M.V, ∀ U' : paracompactOpens Y,
      U' ≤ U V₀ ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (M.ι.app (op U')) :=
    fun V₀ ↦ (hUEx V₀).choose_spec
  have hAnti : ∀ {V₀ V₁ : Finset M.V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀ := by
    intro V₀ V₁ hsub
    rw [hU V₀ (U V₁)]
    exact (orderedSubSimplex_mono hsub).trans ((hU V₁ (U V₁)).1 (le_refl _))
  have hTop : (U ∅).1 = ⊤ := by
    have hle : (⊤ : paracompactOpens Y) ≤ U ∅ := by
      rw [hU ∅ ⊤]
      simp [orderedSubSimplex_empty]
    exact le_antisymm le_top hle
  -- Step 3: Transport the cellular case across `M.F' ≅ cellularPresheafOfSupport U hAnti`.
  let eCell : M.F' ≅ cellularPresheafOfSupport U hAnti :=
    cellularModelIsoOfSupport M U hU hAnti
  have hCellWE :
      letI := spacesOverBaseModelCategory X (paracompactOpens X)
      WeakEquivalence (baseChangeComparison p (cellularPresheafOfSupport U hAnti)) :=
    isWeakEquivalence_baseChangeComparison_cellular p U hAnti hTop
  have hMF'WE :
      letI := spacesOverBaseModelCategory X (paracompactOpens X)
      WeakEquivalence (baseChangeComparison p M.F') := by
    let _ := spacesOverBaseModelCategory X (paracompactOpens X)
    have hNat := baseChangeComparison_naturality p eCell.hom
    have hComp : WeakEquivalence
        (baseChangeComparison p M.F' ≫
          (pullbackOver p).map
            ((relativeRealizationFunctor Y (paracompactOpens Y)).map eCell.hom)) := by
      rw [← hNat]; infer_instance
    exact weakEquivalence_of_postcomp (baseChangeComparison p M.F')
      ((pullbackOver p).map ((relativeRealizationFunctor Y (paracompactOpens Y)).map eCell.hom))
  -- Step 4: Transfer across the zig-zag `M.F' ← Q → F_cone` via a cofibrant replacement of `M.F''`.
  have hZigZag :
      ∃ (Q : (paracompactOpens Y)ᵒᵖ ⥤ SSet.{u}) (α₁ : Q ⟶ M.F') (α₂ : Q ⟶ F_cone),
        (letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ;
          IsCofibrant Q ∧ WeakEquivalence α₁ ∧ WeakEquivalence α₂) := by
    let _ := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ
    let Q := CofibrantObject.HoCat.resolutionObj M.F''
    let pQ : Q ⟶ M.F'' := CofibrantObject.HoCat.pResolutionObj M.F''
    have hWE1 : WeakEquivalence M.toF' := by
      rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_weakEquivalences]
      exact M.weakEquiv_toF'
    have hWE2 : WeakEquivalence M.toF := by
      rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_weakEquivalences]
      exact M.weakEquiv_toF
    exact ⟨Q, pQ ≫ M.toF', pQ ≫ M.toF, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨Q, α₁, α₂, hQ⟩ := hZigZag
  have : letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; IsCofibrant Q := hQ.1
  have : letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; WeakEquivalence α₁ :=
    hQ.2.1
  have : letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; WeakEquivalence α₂ :=
    hQ.2.2
  have : letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; IsCofibrant M.F' :=
    M.isCofibrant
  have : letI := projectiveKanQuillenModelCategory (paracompactOpens Y)ᵒᵖ; IsCofibrant F_cone :=
    hCofCone
  have hQWE :
      letI := spacesOverBaseModelCategory X (paracompactOpens X)
      WeakEquivalence (baseChangeComparison p Q) :=
    (isWeakEquivalence_baseChangeComparison_iff_of_weakEquivalence p α₁).2 hMF'WE
  exact (isWeakEquivalence_baseChangeComparison_iff_of_weakEquivalence p α₂).1 hQWE

end BaseChangeProposition7151

end

end HigherToposTheory.BaseChangeRealization
