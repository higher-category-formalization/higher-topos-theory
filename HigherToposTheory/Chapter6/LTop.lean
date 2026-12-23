module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LTopSubcategory

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ToposRepresentability
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter6.ToposRepresentability

/-!
# The ∞-categories `LTop` and `RTop` of ∞-topoi (HTT Definition 6.3.1.5)

This module completes [HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)
(April 9, 2017, printed p. 601). The subcategory `LTop.{u} ⊆ largeCatInfinity.{u}` of clauses
(1)–(2) is the one defined in `HigherToposTheory.Chapter6.LTopSubcategory`; this module adds the
subcategory `RTop.{u}` of clauses (1) and (3), spanned by ∞-topoi (`IsInfinityTopos.{u, u + 1}`)
and the functors `f_* : X ⟶ Y` admitting a left-exact left adjoint.

We construct a general subcategory subcomplex `catInfinitySubcategory` of `largeCatInfinity.{u}`
for any object predicate and homotopy-invariant, identity-and-composition-closed morphism predicate,
prove that it is a quasicategory determined by its vertices and edges, and define `RTop.{u}` with it
(`quasicategory_RTop`). Its vertices and edges are characterized by `mem_RTop_vertex_iff` and
`mem_RTop_edge_iff`, mirroring `mem_LTop_vertex_iff` and `mem_LTop_edge_iff`; for ∞-topoi `X`, `Y`,
`mem_LTop_edgeEquiv_symm_iff` and `mem_RTop_edgeEquiv_symm_iff` say when the edge classifying a
functor `X ⟶ Y` lies in `LTop.{u}` or `RTop.{u}`. Applied to the data `LTopData` of clauses (1)–(2) (left-exact functors
preserving `u`-small colimits), the same construction recovers `LTop.{u}` exactly
(`catInfinitySubcategory_LTopData_eq_LTop`), because left exactness and preservation of finite
limits agree for functors out of an ∞-topos
(`isLeftExact_iff_preservesFiniteLimits_of_isInfinityTopos`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Homotopy descent along universe lifting -/

private theorem areHomotopic_of_ulift {A B : SSet.{u + 1}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map f)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map g)) :
    AreHomotopic f g := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  obtain ⟨H', h₀, h₁, hH'⟩ := exists_equivalenceCylinder_of_homotopic h
  let e1 : L.obj (Δ[1] : SSet.{u + 1}) ≅ (Δ[1] : SSet.{u + 2}) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm)))
      (by intro _ _ _; apply ConcreteCategory.hom_ext; intro _; rfl)
  let H : A ⊗ Δ[1] ⟶ B :=
    fullyFaithfulSSetULift.preimage
      ((Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) ≫ H')
  have hH_map : L.map H =
      (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) ≫ H' :=
    fullyFaithfulSSetULift.map_preimage _
  have hμ_fst : (Functor.Monoidal.μIso L A Δ[1]).inv ≫ CartesianMonoidalCategory.fst _ _ =
      L.map (CartesianMonoidalCategory.fst _ _) := by
    rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst L A Δ[1]).symm
  have hμ_snd : (Functor.Monoidal.μIso L A Δ[1]).inv ≫ CartesianMonoidalCategory.snd _ _ =
      L.map (CartesianMonoidalCategory.snd _ _) := by
    rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd L A Δ[1]).symm
  have hι₀ : L.map SSet.ι₀ ≫ (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) =
      SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
        hμ_fst, ← L.map_comp]
      simp [SSet.ι₀]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        ← Category.assoc ((Functor.Monoidal.μIso L A Δ[1]).inv), hμ_snd, ← Category.assoc,
        ← L.map_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
  have hι₁ : L.map SSet.ι₁ ≫ (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) =
      SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
        hμ_fst, ← L.map_comp]
      simp [SSet.ι₁]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        ← Category.assoc ((Functor.Monoidal.μIso L A Δ[1]).inv), hμ_snd, ← Category.assoc,
        ← L.map_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
  have hH₀ : SSet.ι₀ ≫ H = f := by
    apply fullyFaithfulSSetULift.map_injective
    rw [L.map_comp, hH_map]
    calc L.map SSet.ι₀ ≫ (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) ≫ H'
        = (L.map SSet.ι₀ ≫ (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom)) ≫ H' := by
          simp only [Category.assoc]
      _ = SSet.ι₀ ≫ H' := by rw [hι₀]
      _ = L.map f := h₀
  have hH₁ : SSet.ι₁ ≫ H = g := by
    apply fullyFaithfulSSetULift.map_injective
    rw [L.map_comp, hH_map]
    calc L.map SSet.ι₁ ≫ (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) ≫ H'
        = (L.map SSet.ι₁ ≫ (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom)) ≫ H' := by
          simp only [Category.assoc]
      _ = SSet.ι₁ ≫ H' := by rw [hι₁]
      _ = L.map g := h₁
  have hEq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro x
    have hx := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H').1 hH' (ULift.up x)
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct
      (SSet.Edge.mk' (cylinderEdge H' (ULift.up x)))).1 hx
    have hedge : ULift.up (cylinderEdge H x) = cylinderEdge H' (ULift.up x) := by
      unfold cylinderEdge
      have hcomm : L.map (IntervalCorrespondence.intervalEdge x) ≫
          (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) =
          e1.hom ≫ IntervalCorrespondence.intervalEdge (ULift.up x : (L.obj A) _⦋0⦌) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
            Category.comp_id, hμ_fst, ← L.map_comp]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
            ← Category.assoc ((Functor.Monoidal.μIso L A Δ[1]).inv), hμ_snd, ← Category.assoc,
            ← L.map_comp]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      have hlhs : ULift.up (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge x ≫ H)) =
          SSet.yonedaEquiv (e1.inv ≫ L.map (IntervalCorrespondence.intervalEdge x ≫ H)) := rfl
      rw [hlhs, L.map_comp, hH_map]
      have hstep : e1.inv ≫ L.map (IntervalCorrespondence.intervalEdge x) ≫
          (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) ≫ H' =
          IntervalCorrespondence.intervalEdge (ULift.up x : (L.obj A) _⦋0⦌) ≫ H' := by
        calc e1.inv ≫ L.map (IntervalCorrespondence.intervalEdge x) ≫
              (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom) ≫ H'
            = e1.inv ≫ (L.map (IntervalCorrespondence.intervalEdge x) ≫
              (Functor.Monoidal.μIso L A Δ[1]).inv ≫ (𝟙 (L.obj A) ⊗ₘ e1.hom)) ≫ H' := by
              simp only [Category.assoc]
          _ = (e1.inv ≫ e1.hom) ≫ IntervalCorrespondence.intervalEdge (ULift.up x : (L.obj A) _⦋0⦌) ≫ H' := by
              rw [hcomm]; simp only [Category.assoc]
          _ = _ := by rw [Iso.inv_hom_id, Category.id_comp]
      rw [hstep]
    have hdown : (cylinderEdge H' (ULift.up x)).down = cylinderEdge H x :=
      congrArg ULift.down hedge.symm
    let eDown : B.Edge _ _ :=
      SSet.Edge.mk (cylinderEdge H' (ULift.up x)).down
        (congrArg ULift.down (SSet.Edge.mk' (cylinderEdge H' (ULift.up x))).src_eq)
        (congrArg ULift.down (SSet.Edge.mk' (cylinderEdge H' (ULift.up x))).tgt_eq)
    have hDownIso : IsIso (SSet.HomotopyCategory.homMk eDown) := by
      refine (isIso_homMk_iff_nonempty_invStruct eDown).2 ⟨{
        inv := SSet.Edge.mk inv.inv.edge.down
          (congrArg ULift.down inv.inv.src_eq) (congrArg ULift.down inv.inv.tgt_eq)
        homInvId := SSet.Edge.CompStruct.mk inv.homInvId.simplex.down
          (congrArg ULift.down inv.homInvId.d₂)
          (congrArg ULift.down inv.homInvId.d₀)
          (congrArg ULift.down inv.homInvId.d₁)
        invHomId := SSet.Edge.CompStruct.mk inv.invHomId.simplex.down
          (congrArg ULift.down inv.invHomId.d₂)
          (congrArg ULift.down inv.invHomId.d₀)
          (congrArg ULift.down inv.invHomId.d₁) }⟩
    exact isIso_homMk_of_edge_eq eDown (SSet.Edge.mk' (cylinderEdge H x)) hdown hDownIso
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (isoClass_of_equivalenceCylinder H hH₀ hH₁ hEq)

/-! ### Subcategories of `largeCatInfinity` -/

/-- The order-preserving map `⦋1⦌ ⟶ ⦋n⦌` sending `0 ↦ i` and `1 ↦ j` for `i ≤ j`. -/
private def edgeHom {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_refl i
    · exact hij
    · exact absurd hab (by decide)
    · exact le_refl j⟩

/-- The `i`-th vertex of a simplex `σ : Δ[n] ⟶ largeCatInfinity.{u}`, viewed as a
`SmallQuasicategory.{u + 1}`. -/
def catInfinitySimplexObj {n : ℕ} (σ : largeCatInfinity.{u} _⦋n⦌) (i : Fin (n + 1)) :
    SmallQuasicategory.{u + 1} :=
  catInfinity.vertexEquiv (largeCatInfinity.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ)

private theorem catInfinitySimplexObj_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : largeCatInfinity.{u} _⦋n⦌) (i : Fin (m + 1)) :
    catInfinitySimplexObj (largeCatInfinity.{u}.map α.op σ) i =
      catInfinitySimplexObj σ (α.toOrderHom i) := by
  dsimp only [catInfinitySimplexObj]
  congr 1
  change (largeCatInfinity.{u}.map α.op ≫ largeCatInfinity.{u}.map _) σ = _
  rw [← largeCatInfinity.{u}.map_comp, ← op_comp]
  have hcomp : SimplexCategory.const ⦋0⦌ ⦋m⦌ i ≫ α =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (α.toOrderHom i) := by
    ext k; fin_cases k; rfl
  rw [hcomp]

/-- The `(i, j)`-edge of a simplex `σ : Δ[n] ⟶ largeCatInfinity.{u}` for `i ≤ j`, as a
`CoherentNerveEdge`. -/
private def catInfinitySimplexEdge {n : ℕ} (σ : largeCatInfinity.{u} _⦋n⦌)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from catInfinitySimplexObj σ i)
      (catInfinitySimplexObj σ j) :=
  let e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    SSet.stdSimplex.map (edgeHom hij) ≫ SSet.yonedaEquiv.symm σ
  ⟨e, by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ e)) = _
    dsimp only [e, catInfinitySimplexObj]
    rw [← Category.assoc, ← SSet.stdSimplex.map_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    have hcomp : SimplexCategory.δ (1 : Fin 2) ≫ edgeHom hij = SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
      ext k; fin_cases k; rfl
    rw [hcomp]; rfl, by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ e)) = _
    dsimp only [e, catInfinitySimplexObj]
    rw [← Category.assoc, ← SSet.stdSimplex.map_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    have hcomp : SimplexCategory.δ (0 : Fin 2) ≫ edgeHom hij = SimplexCategory.const ⦋0⦌ ⦋n⦌ j := by
      ext k; fin_cases k; rfl
    rw [hcomp]; rfl⟩

/-- The `(i, j)`-edge functor of a simplex `σ : Δ[n] ⟶ largeCatInfinity.{u}` for `i ≤ j`. -/
def catInfinitySimplexFunctor {n : ℕ} (σ : largeCatInfinity.{u} _⦋n⦌)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    (catInfinitySimplexObj σ i).1 ⟶ (catInfinitySimplexObj σ j).1 :=
  catInfinity.edgeEquiv (catInfinitySimplexObj σ i) (catInfinitySimplexObj σ j)
    (catInfinitySimplexEdge σ hij)

private theorem catInfinity_edgeEquiv_heq {X₁ Y₁ X₂ Y₂ : SmallQuasicategory.{u + 1}}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (e₁ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from X₁) Y₁)
    (e₂ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from X₂) Y₂)
    (he : e₁.val = e₂.val) :
    HEq (catInfinity.edgeEquiv X₁ Y₁ e₁) (catInfinity.edgeEquiv X₂ Y₂ e₂) := by
  subst hX; subst hY
  have : e₁ = e₂ := Subtype.ext he
  subst this; exact HEq.rfl

private theorem catInfinitySimplexFunctor_map_heq {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : largeCatInfinity.{u} _⦋n⦌) {i j : Fin (m + 1)} (hij : i ≤ j) :
    HEq (catInfinitySimplexFunctor (largeCatInfinity.{u}.map α.op σ) hij)
      (catInfinitySimplexFunctor σ (α.toOrderHom.monotone hij)) := by
  apply catInfinity_edgeEquiv_heq (catInfinitySimplexObj_map α σ i) (catInfinitySimplexObj_map α σ j)
  dsimp only [catInfinitySimplexEdge]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, SSet.yonedaEquiv_map]
  change (largeCatInfinity.{u}.map α.op ≫ largeCatInfinity.{u}.map (edgeHom hij).op) σ = _
  rw [← largeCatInfinity.{u}.map_comp, ← op_comp]
  have hcomp : edgeHom hij ≫ α = edgeHom (α.toOrderHom.monotone hij) := by
    ext k; fin_cases k <;> rfl
  rw [hcomp]; rfl

/-- Data defining a subcategory of `largeCatInfinity.{u}`: an object predicate and a
homotopy-invariant morphism predicate closed under identities and composition. -/
structure CatInfinitySubcategoryData where
  obj : SmallQuasicategory.{u + 1} → Prop
  hom : ∀ {X Y : SmallQuasicategory.{u + 1}}, obj X → obj Y → (X.1 ⟶ Y.1) → Prop
  hom_id : ∀ {X : SmallQuasicategory.{u + 1}} (hX : obj X), hom hX hX (𝟙 X.1)
  hom_comp_of_areHomotopic :
    ∀ {X Y Z : SmallQuasicategory.{u + 1}} {hX : obj X} {hY : obj Y} {hZ : obj Z}
      {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {h : X.1 ⟶ Z.1},
      hom hX hY f → hom hY hZ g → AreHomotopic h (f ≫ g) → hom hX hZ h

private theorem CatInfinitySubcategoryData.hom_cast (D : CatInfinitySubcategoryData.{u})
    {X₁ Y₁ X₂ Y₂ : SmallQuasicategory.{u + 1}}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {hx₁ : D.obj X₁} {hy₁ : D.obj Y₁} {hx₂ : D.obj X₂} {hy₂ : D.obj Y₂}
    {f₁ : X₁.1 ⟶ Y₁.1} {f₂ : X₂.1 ⟶ Y₂.1}
    (hf : HEq f₁ f₂) (h : D.hom hx₁ hy₁ f₁) : D.hom hx₂ hy₂ f₂ := by
  subst hX; subst hY
  cases eq_of_heq hf
  exact h

/-- The simplicial subcomplex of `largeCatInfinity.{u}` spanned by the objects and morphisms of
`D : CatInfinitySubcategoryData.{u}`. -/
def catInfinitySubcategory (D : CatInfinitySubcategoryData.{u}) :
    largeCatInfinity.{u}.Subcomplex where
  obj d := { σ | ∃ hobj : ∀ i : Fin (d.unop.len + 1), D.obj (catInfinitySimplexObj σ i),
    ∀ {i j : Fin (d.unop.len + 1)} (hij : i ≤ j),
      D.hom (hobj i) (hobj j) (catInfinitySimplexFunctor σ hij) }
  map {d₁ d₂} f := by
    intro σ hσ
    rcases hσ with ⟨hobj, hhom⟩
    refine ⟨fun i ↦ (catInfinitySimplexObj_map f.unop σ i).symm ▸ hobj (f.unop.toOrderHom i),
      fun {i j} hij ↦ ?_⟩
    exact D.hom_cast (catInfinitySimplexObj_map f.unop σ i).symm
      (catInfinitySimplexObj_map f.unop σ j).symm
      (catInfinitySimplexFunctor_map_heq f.unop σ hij).symm
      (hhom (f.unop.toOrderHom.monotone hij))

/-- A degenerate edge in `largeCatInfinity` corresponds to the identity functor. -/
private theorem catInfinitySimplexFunctor_refl {n : ℕ} (σ : largeCatInfinity.{u} _⦋n⦌)
    (i : Fin (n + 1)) :
    catInfinitySimplexFunctor σ (le_refl i) = 𝟙 (catInfinitySimplexObj σ i).1 := by
  let C : SmallQuasicategory.{u + 1} := catInfinitySimplexObj σ i
  let C' : catInfinitySimplicial.{u + 1} := C
  let eC : CoherentNerveEdge C' C' := catInfinitySimplexEdge σ (le_refl i)
  have hconst : eC.val = SSet.const (catInfinity.vertexEquiv.symm C) := by
    apply SSet.yonedaEquiv.injective
    dsimp only [eC, catInfinitySimplexEdge, C, catInfinitySimplexObj]
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
    change largeCatInfinity.{u}.map (edgeHom (le_refl i)).op σ =
      (largeCatInfinity.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op ≫
        largeCatInfinity.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) σ
    rw [← largeCatInfinity.{u}.map_comp, ← op_comp]
    have hcomp : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ i =
        edgeHom (le_refl i) := by
      ext k; fin_cases k <;> rfl
    rw [hcomp]
  have hid_pt : (SSet.unitHomEquiv (C' ⟶[SSet.{u + 2}] C')).symm
      (coherentNerveEdgeEquiv C' C' eC) = eId SSet.{u + 2} C' := by
    rw [coherentNerveEdgeEquiv_apply]
    have hconst' : SSet.yonedaEquiv eC.val =
        (simplicialNerveFunctor.obj catInfinitySimplicial.{u + 1}).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (catInfinity.vertexEquiv.symm C) := by
      rw [hconst]; rfl
    have hev : (SSet.yonedaEquiv eC.val).map coherentIntervalSource coherentIntervalTarget ≫
        eqToHom (by rw [← coherentNerveEdge_source, eC.property.1,
          ← coherentNerveEdge_target, eC.property.2]) =
        SSet.const (SSet.unitHomEquiv (C' ⟶[SSet.{u + 2}] C') (eId SSet.{u + 2} C')) := by
      let v := catInfinity.vertexEquiv.symm C
      let o₀ : cosimplicialThickening.{u + 2}.obj ⦋0⦌ := SimplicialThickening.mk (ULift.up 0)
      have hv0 : v.obj o₀ = C' := by
        rw [← coherentNerveVertexEquiv_eval]
        exact Equiv.apply_symm_apply (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}) C'
      have hmap_id : (((simplicialNerveFunctor.obj catInfinitySimplicial.{u + 1}).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v).map
          coherentIntervalSource coherentIntervalTarget) =
          SSet.const (SSet.unitHomEquiv (v.obj o₀ ⟶[SSet.{u + 2}] v.obj o₀)
            (eId SSet.{u + 2} (v.obj o₀))) := by
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro q
        have h1 : ((cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).map
            coherentIntervalSource coherentIntervalTarget).app m q =
            (eId SSet.{u + 2} o₀).app m PUnit.unit :=
          nerve.ext_of_isThin (C := SimplicialThickening.Path o₀.as o₀.as)
            (funext fun _ ↦ Subsingleton.elim _ _)
        have h2 := ConcreteCategory.congr_hom (congr_app (v.map_id o₀) m) PUnit.unit
        have h3 := ConcreteCategory.congr_hom
          ((eId SSet.{u + 2} (v.obj o₀)).naturality (SimplexCategory.const m.unop ⦋0⦌ 0).op)
          PUnit.unit
        change (v.map o₀ o₀).app m
          (((cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).map
            coherentIntervalSource coherentIntervalTarget).app m q) =
          (v.obj o₀ ⟶[SSet.{u + 2}] v.obj o₀).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
            ((eId SSet.{u + 2} (v.obj o₀)).app (op ⦋0⦌) PUnit.unit)
        rw [h1]
        exact h2.trans h3
      have hconst_eqToHom : ∀ {A B : catInfinitySimplicial.{u + 1}} (hAB : A = B)
          {Z : SSet.{u + 2}},
          (SSet.const (SSet.unitHomEquiv (A ⟶[SSet.{u + 2}] A) (eId SSet.{u + 2} A)) : Z ⟶ _) ≫
            eqToHom (by rw [hAB]) =
          SSet.const (SSet.unitHomEquiv (B ⟶[SSet.{u + 2}] B) (eId SSet.{u + 2} B)) := by
        intro A B hAB Z; subst hAB; simp
      generalize_proofs heq
      revert heq
      rw [hconst']
      intro heq
      rw [hmap_id]
      exact hconst_eqToHom hv0
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change (((SSet.yonedaEquiv eC.val).map coherentIntervalSource coherentIntervalTarget ≫ _).app (op ⦋0⦌)) _ = _
    rw [hev]
    change (C' ⟶[SSet.{u + 2}] C').map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl
  change (catInfinity.homPointEquiv C C).symm
    ((SSet.unitHomEquiv (C' ⟶[SSet.{u + 2}] C')).symm (coherentNerveEdgeEquiv C' C' eC)) = 𝟙 C.1
  rw [hid_pt]
  exact (catInfinity.homPointEquiv C C).symm_apply_eq.2 (catInfinity.homPointEquiv_id C).symm

/-- Every subcategory `catInfinitySubcategory D` of `largeCatInfinity.{u}` is a quasicategory. -/
theorem quasicategory_catInfinitySubcategory (D : CatInfinitySubcategoryData.{u}) :
    (catInfinitySubcategory D : SSet.{u + 2}).Quasicategory := by
  constructor
  intro n k f hk0 hkn
  let : largeCatInfinity.{u}.Quasicategory := catInfinity.quasicategory
  obtain ⟨l_map, hl_fac⟩ := SSet.Quasicategory.hornFilling hk0 hkn (f ≫ (catInfinitySubcategory D).ι)
  let σ : largeCatInfinity.{u} _⦋n + 2⦌ := SSet.yonedaEquiv l_map
  have hface_mem : ∀ r : Fin (n + 3), r ≠ k →
      largeCatInfinity.{u}.δ r σ ∈ (catInfinitySubcategory D).obj (op ⦋n + 1⦌) := by
    intro r hr
    have hfac : stdSimplex.δ r ≫ l_map = SSet.horn.ι k r hr ≫ f ≫ (catInfinitySubcategory D).ι := by
      rw [← SSet.horn.ι_ι k r hr, Category.assoc, ← hl_fac]
    have heq : largeCatInfinity.{u}.δ r σ =
        ((catInfinitySubcategory D).ι.app (op ⦋n + 1⦌))
          (SSet.yonedaEquiv (SSet.horn.ι k r hr ≫ f)) := by
      dsimp only [σ]
      rw [← stdSimplex.yonedaEquiv_δ_comp, hfac, ← Category.assoc, SSet.yonedaEquiv_comp]
    rw [heq]
    exact (SSet.yonedaEquiv (SSet.horn.ι k r hr ≫ f)).property
  -- Every vertex `i` lies in some face `r ≠ k`.
  have hobj : ∀ i : Fin (n + 3), D.obj (catInfinitySimplexObj σ i) := by
    intro i
    have hex : ∃ r : Fin (n + 3), r ≠ k ∧ r ≠ i := by
      by_cases h0 : (0 : Fin (n + 3)) ≠ k ∧ (0 : Fin (n + 3)) ≠ i
      · exact ⟨0, h0⟩
      · by_cases h1 : (1 : Fin (n + 3)) ≠ k ∧ (1 : Fin (n + 3)) ≠ i
        · exact ⟨1, h1⟩
        · refine ⟨Fin.last (n + 2), ne_of_gt hkn, ?_⟩
          intro hi
          have hk0' : (0 : Fin (n + 3)) ≠ k := ne_of_lt hk0
          have hi0 : (0 : Fin (n + 3)) = i := by by_contra hne; exact h0 ⟨hk0', hne⟩
          exact absurd (congrArg Fin.val (hi0.trans hi.symm)) (by simp)
    obtain ⟨r, hrk, hri⟩ := hex
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hri.symm
    rcases hface_mem r hrk with ⟨hobj_r, _⟩
    have hEq := catInfinitySimplexObj_map (SimplexCategory.δ r) σ i'
    have hval : (SimplexCategory.δ r).toOrderHom i' = i := hi'
    rw [hval] at hEq
    exact hEq ▸ hobj_r i'
  -- Every edge `i ≤ j` satisfies `D.hom`.
  have hhom : ∀ {i j : Fin (n + 3)} (hij : i ≤ j),
      D.hom (hobj i) (hobj j) (catInfinitySimplexFunctor σ hij) := by
    intro i j hij
    by_cases heq_ij : i = j
    · subst heq_ij
      rw [catInfinitySimplexFunctor_refl]
      exact D.hom_id (hobj i)
    · by_cases hex : ∃ r : Fin (n + 3), r ≠ k ∧ r ≠ i ∧ r ≠ j
      · obtain ⟨r, hrk, hri, hrj⟩ := hex
        obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hri.symm
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hrj.symm
        have hle' : i' ≤ j' :=
          (Fin.succAbove_le_succAbove_iff (p := r)).1 (by rw [hi', hj']; exact hij)
        rcases hface_mem r hrk with ⟨hobj_r, hhom_r⟩
        have hobj_i : catInfinitySimplexObj (largeCatInfinity.δ r σ) i' = catInfinitySimplexObj σ i := by
          have h := catInfinitySimplexObj_map (SimplexCategory.δ r) σ i'
          exact h.trans (congrArg (catInfinitySimplexObj σ) hi')
        have hobj_j : catInfinitySimplexObj (largeCatInfinity.δ r σ) j' = catInfinitySimplexObj σ j := by
          have h := catInfinitySimplexObj_map (SimplexCategory.δ r) σ j'
          exact h.trans (congrArg (catInfinitySimplexObj σ) hj')
        have hf_eq : HEq (catInfinitySimplexFunctor (largeCatInfinity.δ r σ) hle')
            (catInfinitySimplexFunctor σ hij) := by
          have h1 := catInfinitySimplexFunctor_map_heq (SimplexCategory.δ r) σ hle'
          refine h1.trans (catInfinity_edgeEquiv_heq
            (congrArg (catInfinitySimplexObj σ) hi') (congrArg (catInfinitySimplexObj σ) hj') _ _ ?_)
          dsimp only [catInfinitySimplexEdge]
          congr 1; congr 1; ext t; fin_cases t
          · exact congrArg Fin.val hi'
          · exact congrArg Fin.val hj'
        exact D.hom_cast hobj_i hobj_j hf_eq (hhom_r hle')
      · -- No `r ∉ {k, i, j}` exists: forces `n = 0`, `k = 1`, `i = 0`, `j = 2`.
        have hn0 : n = 0 := by
          by_contra hn
          have hcard : Fintype.card (Fin (n + 3)) = n + 3 := Fintype.card_fin _
          have hsub : ({k, i, j} : Finset (Fin (n + 3))).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))
          have hlt : ({k, i, j} : Finset (Fin (n + 3))).card < (Finset.univ : Finset (Fin (n + 3))).card := by
            rw [Finset.card_univ, hcard]; omega
          obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          exact hex ⟨r, hr.1, hr.2.1, hr.2.2⟩
        subst hn0
        have hk1 : k = (1 : Fin 3) := by fin_cases k <;> simp_all
        have hi0 : i = (0 : Fin 3) := by
          fin_cases i
          · rfl
          · exfalso; refine hex ⟨0, by rw [hk1]; decide, by decide, ?_⟩
            intro h0; exact heq_ij (le_antisymm hij (h0 ▸ by decide))
          · exfalso; refine hex ⟨0, by rw [hk1]; decide, by decide, ?_⟩
            intro h0; exact absurd (h0 ▸ hij) (by decide)
        have hj2 : j = (2 : Fin 3) := by
          fin_cases j
          · exact absurd (hi0 ▸ heq_ij) (by decide)
          · exfalso; exact hex ⟨2, by rw [hk1]; decide, by rw [hi0]; decide, by decide⟩
          · rfl
        subst hi0; subst hj2
        let C₀ := catInfinitySimplexObj σ (0 : Fin 3)
        let C₁ := catInfinitySimplexObj σ (1 : Fin 3)
        let C₂ := catInfinitySimplexObj σ (2 : Fin 3)
        let f₀₁ : C₀.1 ⟶ C₁.1 := catInfinitySimplexFunctor σ (by decide : (0 : Fin 3) ≤ 1)
        let f₁₂ : C₁.1 ⟶ C₂.1 := catInfinitySimplexFunctor σ (by decide : (1 : Fin 3) ≤ 2)
        let h₀₂ : C₀.1 ⟶ C₂.1 := catInfinitySimplexFunctor σ (by decide : (0 : Fin 3) ≤ 2)
        have hf₀₁ : D.hom (hobj 0) (hobj 1) f₀₁ := by
          have hr2 : (2 : Fin 3) ≠ k := by rw [hk1]; decide
          rcases hface_mem 2 hr2 with ⟨hobj_2, hhom_2⟩
          exact D.hom_cast (catInfinitySimplexObj_map (SimplexCategory.δ 2) σ 0)
            (catInfinitySimplexObj_map (SimplexCategory.δ 2) σ 1)
            (catInfinitySimplexFunctor_map_heq (SimplexCategory.δ 2) σ (by decide : (0 : Fin 2) ≤ 1))
            (hhom_2 (by decide : (0 : Fin 2) ≤ 1))
        have hf₁₂ : D.hom (hobj 1) (hobj 2) f₁₂ := by
          have hr0 : (0 : Fin 3) ≠ k := by rw [hk1]; decide
          rcases hface_mem 0 hr0 with ⟨hobj_0, hhom_0⟩
          exact D.hom_cast (catInfinitySimplexObj_map (SimplexCategory.δ 0) σ 0)
            (catInfinitySimplexObj_map (SimplexCategory.δ 0) σ 1)
            (catInfinitySimplexFunctor_map_heq (SimplexCategory.δ 0) σ (by decide : (0 : Fin 2) ≤ 1))
            (hhom_0 (by decide : (0 : Fin 2) ≤ 1))
        let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 2).ι ≫ l_map
        have hσ : SSet.yonedaEquiv.symm σ = l_map := Equiv.symm_apply_apply _ _
        have hb2 : boundary.ι (2 : Fin 3) ≫ b = ((catInfinity.edgeEquiv C₀ C₁).symm f₀₁).val := by
          dsimp only [b, f₀₁, catInfinitySimplexFunctor]
          rw [Equiv.symm_apply_apply, ← Category.assoc, boundary.ι_ι]
          change stdSimplex.δ (2 : Fin 3) ≫ l_map =
            SSet.stdSimplex.map (edgeHom (by decide : (0 : Fin 3) ≤ 1)) ≫ SSet.yonedaEquiv.symm σ
          rw [hσ]; congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl
        have hb0 : boundary.ι (0 : Fin 3) ≫ b = ((catInfinity.edgeEquiv C₁ C₂).symm f₁₂).val := by
          dsimp only [b, f₁₂, catInfinitySimplexFunctor]
          rw [Equiv.symm_apply_apply, ← Category.assoc, boundary.ι_ι]
          change stdSimplex.δ (0 : Fin 3) ≫ l_map =
            SSet.stdSimplex.map (edgeHom (by decide : (1 : Fin 3) ≤ 2)) ≫ SSet.yonedaEquiv.symm σ
          rw [hσ]; congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl
        have hb1 : boundary.ι (1 : Fin 3) ≫ b = ((catInfinity.edgeEquiv C₀ C₂).symm h₀₂).val := by
          dsimp only [b, h₀₂, catInfinitySimplexFunctor]
          rw [Equiv.symm_apply_apply, ← Category.assoc, boundary.ι_ι]
          change stdSimplex.δ (1 : Fin 3) ≫ l_map =
            SSet.stdSimplex.map (edgeHom (by decide : (0 : Fin 3) ≤ 2)) ≫ SSet.yonedaEquiv.symm σ
          rw [hσ]; congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t <;> rfl
        obtain ⟨e, he⟩ := (catInfinity.exists_twoSimplex_iff b hb2 hb0 hb1).1 ⟨l_map, rfl⟩
        let : C₂.1.Quasicategory := C₂.2
        let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C₂.1).Quasicategory :=
          (quasicategory_ulift_iff C₂.1).2 inferInstance
        let : IsIso (SSet.HomotopyCategory.homMk e) := he
        have hhom_ulift : AreHomotopic
            ((SSet.uliftFunctor.{u + 2, u + 1}).map h₀₂)
            ((SSet.uliftFunctor.{u + 2, u + 1}).map (f₀₁ ≫ f₁₂)) := by
          apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
          apply Quotient.sound
          exact ⟨@asIso _ _ _ _ (SSet.HomotopyCategory.homMk e) he⟩
        exact D.hom_comp_of_areHomotopic hf₀₁ hf₁₂ (areHomotopic_of_ulift hhom_ulift)
  have hrange : Subcomplex.range l_map ≤ catInfinitySubcategory D := by
    intro d s hs
    rcases hs with ⟨t, rfl⟩
    have hσ_eq : l_map = SSet.yonedaEquiv.symm σ := (Equiv.symm_apply_apply SSet.yonedaEquiv l_map).symm
    have ht : l_map.app d t = largeCatInfinity.{u}.map (stdSimplex.objEquiv t).op σ := by
      rw [hσ_eq]; rfl
    rw [ht]
    exact (catInfinitySubcategory D).map (stdSimplex.objEquiv t).op ⟨hobj, hhom⟩
  refine ⟨Subcomplex.lift l_map hrange, ?_⟩
  apply (cancel_mono (catInfinitySubcategory D).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hl_fac]

/-! ### HTT Definition 6.3.1.5: `LTop` and `RTop` -/

/-- `IsLeftExact` is preserved under homotopy equivalence of functors. -/
theorem isLeftExact_iff_of_areHomotopic {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    IsLeftExact f ↔ IsLeftExact g := by
  change IsKappaLeftExact f Cardinal.aleph0 ↔ IsKappaLeftExact g Cardinal.aleph0
  rw [isKappaLeftExact_iff_op, isKappaLeftExact_iff_op]
  let : B.op.Quasicategory := quasicategory_op
  have hop : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g) := areHomotopic_op h
  exact isKappaRightExact_iff_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hop)

/-- The identity functor on any quasicategory is left exact. -/
theorem isLeftExact_id (A : SSet.{u}) [A.Quasicategory] : IsLeftExact (𝟙 A) := by
  change IsKappaLeftExact (𝟙 A) Cardinal.aleph0
  rw [isKappaLeftExact_iff_op, SSet.opFunctor.map_id]
  let : A.op.Quasicategory := quasicategory_op
  exact isKappaRightExact_of_isCategoricalEquivalence Cardinal.isRegular_aleph0
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (SSet.categoricalEquivalences.of_isIso (𝟙 A.op)))

set_option backward.isDefEq.respectTransparency false in
/-- The subcategory data for `LTop.{u}` (HTT Definition 6.3.1.5(1)–(2)): ∞-topoi and functors
preserving `u`-small colimits and finite limits. -/
@[expose] def LTopData : CatInfinitySubcategoryData.{u} where
  obj X := IsInfinityTopos.{u, u + 1} X.1
  hom _ _ f := PresheafAmbient.PreservesSmallColimits.{u} f ∧ IsLeftExact f
  hom_id {X} _ := by
    let : X.1.Quasicategory := X.2
    refine ⟨fun c hc ↦ ?_, isLeftExact_id X.1⟩
    rwa [Category.comp_id]
  hom_comp_of_areHomotopic {X Y Z} _ _ _ {f g h} hf hg hhom := by
    let : X.1.Quasicategory := X.2
    let : Y.1.Quasicategory := Y.2
    let : Z.1.Quasicategory := Z.2
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · have hfg : IsColimitDiagram (c ≫ (f ≫ g)) := by
        rw [← Category.assoc]
        exact hg.1 (c ≫ f) (hf.1 c hc)
      exact (isColimitDiagram_iff_of_areHomotopic (hhom.comp_left c)).2 hfg
    · exact (isLeftExact_iff_of_areHomotopic hhom).2 (hf.2.comp hg.2)

/-- The subcategory data for `RTop.{u}` (HTT Definition 6.3.1.5(1),(3)): ∞-topoi and functors
admitting a left-exact left adjoint. -/
@[expose] def RTopData : CatInfinitySubcategoryData.{u} where
  obj X := IsInfinityTopos.{u, u + 1} X.1
  hom {X Y} _ _ fR := ∃ fL : Y.1 ⟶ X.1, IsQuasicategoryLeftAdjoint fL fR ∧ IsLeftExact fL
  hom_id {X} _ := by
    let : X.1.Quasicategory := X.2
    exact ⟨𝟙 X.1,
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [Category.id_comp]; exact AreHomotopic.refl _)
        (by rw [Category.id_comp]; exact AreHomotopic.refl _),
      isLeftExact_id X.1⟩
  hom_comp_of_areHomotopic {X Y Z} _ _ _ {f g h} hf hg hhom := by
    let : X.1.Quasicategory := X.2
    let : Y.1.Quasicategory := Y.2
    let : Z.1.Quasicategory := Z.2
    rcases hf with ⟨fL, hfAdj, hfLex⟩
    rcases hg with ⟨gL, hgAdj, hgLex⟩
    refine ⟨gL ≫ fL, ?_, hgLex.comp hfLex⟩
    exact (isQuasicategoryLeftAdjoint_comp gL fL g f hgAdj hfAdj).of_areHomotopic_right hhom.symm

/-- **HTT Definition 6.3.1.5.** The ∞-category `RTop` of ∞-topoi and geometric morphisms
(pushforwards admitting a left-exact left adjoint), as a subcategory of `largeCatInfinity.{u}`. -/
def RTop : largeCatInfinity.{u}.Subcomplex :=
  catInfinitySubcategory RTopData.{u}

/-- `RTop.{u}` is an ∞-category (quasicategory). -/
instance quasicategory_RTop : (RTop.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_catInfinitySubcategory RTopData.{u}

/-! ### Comparison with `LTop` (HTT Definition 6.3.1.5(1)–(2)) -/

/-- Every subcategory `catInfinitySubcategory D` is determined by its vertices and edges. -/
theorem isVertexEdgeDetermined_catInfinitySubcategory (D : CatInfinitySubcategoryData.{u}) :
    IsVertexEdgeDetermined (catInfinitySubcategory D) := by
  intro m σ hv he
  have hobj : ∀ i : Fin (m + 1), D.obj (catInfinitySimplexObj σ i) := fun i ↦ by
    obtain ⟨h, -⟩ := hv i
    exact catInfinitySimplexObj_map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) σ 0 ▸ h 0
  refine ⟨hobj, fun {i j} hij ↦ ?_⟩
  obtain ⟨h, hh⟩ := he (edgeHom hij)
  exact D.hom_cast (catInfinitySimplexObj_map (edgeHom hij) σ 0)
    (catInfinitySimplexObj_map (edgeHom hij) σ 1)
    (catInfinitySimplexFunctor_map_heq (edgeHom hij) σ (show (0 : Fin 2) ≤ 1 by decide))
    (hh (show (0 : Fin 2) ≤ 1 by decide))

private theorem catInfinitySimplexObj_vertex (x : largeCatInfinity.{u} _⦋0⦌) :
    catInfinitySimplexObj x 0 = catInfinity.vertexEquiv x := by
  dsimp only [catInfinitySimplexObj]
  congr 1
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl

private theorem catInfinitySimplexObj_edge_zero (e : largeCatInfinity.{u} _⦋1⦌) :
    catInfinitySimplexObj e 0 = catInfinity.vertexEquiv (largeCatInfinity.{u}.δ 1 e) := by
  have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext k; fin_cases k; rfl
  dsimp only [catInfinitySimplexObj]
  rw [hδ]
  rfl

private theorem catInfinitySimplexObj_edge_one (e : largeCatInfinity.{u} _⦋1⦌) :
    catInfinitySimplexObj e 1 = catInfinity.vertexEquiv (largeCatInfinity.{u}.δ 0 e) := by
  have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext k; fin_cases k; rfl
  dsimp only [catInfinitySimplexObj]
  rw [hδ]
  rfl

private theorem catInfinitySimplexFunctor_edge_heq (e : largeCatInfinity.{u} _⦋1⦌) :
    HEq (catInfinitySimplexFunctor e (show (0 : Fin 2) ≤ 1 by decide))
      (catInfinityEdgeFunctor e) := by
  apply catInfinity_edgeEquiv_heq (catInfinitySimplexObj_edge_zero e)
    (catInfinitySimplexObj_edge_one e)
  have h : edgeHom (show (0 : Fin 2) ≤ 1 by decide) = 𝟙 ⦋1⦌ := by
    ext k; fin_cases k <;> rfl
  change SSet.stdSimplex.map (edgeHom (show (0 : Fin 2) ≤ 1 by decide)) ≫
    SSet.yonedaEquiv.symm e = SSet.yonedaEquiv.symm e
  rw [h, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem iff_of_heq_functor {X₁ Y₁ X₂ Y₂ : SmallQuasicategory.{u + 1}}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : X₁.1 ⟶ Y₁.1} {f₂ : X₂.1 ⟶ Y₂.1} (hf : HEq f₁ f₂)
    (P : ∀ {A B : SSet.{u + 1}}, (A ⟶ B) → Prop) : P f₁ ↔ P f₂ := by
  subst hX; subst hY
  cases eq_of_heq hf
  rfl

/-- For a functor out of an ∞-topos, left exactness (HTT Remark 5.3.2.2) is equivalent to
preservation of finite limit diagrams. -/
theorem isLeftExact_iff_preservesFiniteLimits_of_isInfinityTopos {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (f : X ⟶ Y) :
    IsLeftExact f ↔ PreservesFiniteLimits f := by
  have hX' : AdmitsFiniteColimits X.op := by
    refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
    have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
    obtain ⟨c, hc, hLim⟩ := admitsSmallLimitsOfSize_of_isInfinityTopos hX K p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hLim
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hX' f]
  rfl

/-- On functors between ∞-topoi, the morphism predicate of `LTopData` is `IsLTopMorphism`. -/
theorem LTopData_hom_iff {X Y : SmallQuasicategory.{u + 1}} (hX : LTopData.{u}.obj X)
    (hY : LTopData.{u}.obj Y) (f : X.1 ⟶ Y.1) :
    LTopData.{u}.hom hX hY f ↔ IsLTopMorphism.{u} f := by
  let : X.1.Quasicategory := X.2
  let : Y.1.Quasicategory := Y.2
  exact and_congr Iff.rfl (isLeftExact_iff_preservesFiniteLimits_of_isInfinityTopos hX f)

/-! ### Membership in `catInfinitySubcategory D` and in `RTop` -/

/-- A vertex of `largeCatInfinity.{u}` lies in `catInfinitySubcategory D` iff its underlying
quasicategory satisfies `D.obj`. -/
theorem mem_catInfinitySubcategory_vertex_iff (D : CatInfinitySubcategoryData.{u})
    (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ (catInfinitySubcategory D).obj (op ⦋0⦌) ↔ D.obj (catInfinity.vertexEquiv x) := by
  constructor
  · rintro ⟨hobj, -⟩
    exact catInfinitySimplexObj_vertex x ▸ hobj 0
  · intro hx
    have h0 : ∀ i : Fin 1, D.obj (catInfinitySimplexObj x i) := fun i ↦ by
      rw [Fin.fin_one_eq_zero i, catInfinitySimplexObj_vertex]
      exact hx
    refine ⟨h0, fun {i j} hij ↦ ?_⟩
    obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    rw [catInfinitySimplexFunctor_refl]
    exact D.hom_id (h0 0)

/-- An edge of `largeCatInfinity.{u}` lies in `catInfinitySubcategory D` iff its endpoints
satisfy `D.obj` and its underlying functor satisfies `D.hom`. -/
theorem mem_catInfinitySubcategory_edge_iff (D : CatInfinitySubcategoryData.{u})
    (e : largeCatInfinity.{u} _⦋1⦌) :
    e ∈ (catInfinitySubcategory D).obj (op ⦋1⦌) ↔
      ∃ (h0 : D.obj (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)))
        (h1 : D.obj (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e))),
        D.hom h0 h1 (catInfinityEdgeFunctor e) := by
  constructor
  · rintro ⟨hobj, hhom⟩
    have h0 : D.obj (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)) :=
      catInfinitySimplexObj_edge_zero e ▸ hobj 0
    have h1 : D.obj (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)) :=
      catInfinitySimplexObj_edge_one e ▸ hobj 1
    exact ⟨h0, h1, D.hom_cast (catInfinitySimplexObj_edge_zero e)
      (catInfinitySimplexObj_edge_one e) (catInfinitySimplexFunctor_edge_heq e)
      (hhom (show (0 : Fin 2) ≤ 1 by decide))⟩
  · rintro ⟨h0, h1, hm⟩
    have hobj : ∀ i : Fin 2, D.obj (catInfinitySimplexObj e i) := fun i ↦ by
      fin_cases i
      · exact (catInfinitySimplexObj_edge_zero e).symm ▸ h0
      · exact (catInfinitySimplexObj_edge_one e).symm ▸ h1
    refine ⟨hobj, fun {i j} hij ↦ ?_⟩
    by_cases hij' : i = j
    · subst hij'
      rw [catInfinitySimplexFunctor_refl]
      exact D.hom_id (hobj i)
    · have hi : i = 0 := by
        fin_cases i <;> fin_cases j <;> simp_all
      have hj : j = 1 := by
        fin_cases i <;> fin_cases j <;> simp_all
      subst hi; subst hj
      exact D.hom_cast (catInfinitySimplexObj_edge_zero e).symm
        (catInfinitySimplexObj_edge_one e).symm (catInfinitySimplexFunctor_edge_heq e).symm hm

/-- The edge of `largeCatInfinity.{u}` classifying a functor `f : X ⟶ Y` lies in
`catInfinitySubcategory D` iff `f` satisfies `D.hom`. -/
theorem mem_catInfinitySubcategory_edgeEquiv_symm_iff (D : CatInfinitySubcategoryData.{u})
    {X Y : SmallQuasicategory.{u + 1}} (hX : D.obj X) (hY : D.obj Y) (f : X.1 ⟶ Y.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm f).val ∈
        (catInfinitySubcategory D).obj (op ⦋1⦌) ↔ D.hom hX hY f := by
  let v := (catInfinity.edgeEquiv X Y).symm f
  let e := SSet.yonedaEquiv v.val
  have hsrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e) = X :=
    (congrArg catInfinity.vertexEquiv
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) v.val)).trans v.property.1
  have htgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e) = Y :=
    (congrArg catInfinity.vertexEquiv
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) v.val)).trans v.property.2
  have hF : HEq (catInfinityEdgeFunctor e) f := by
    have h : HEq (catInfinityEdgeFunctor e) (catInfinity.edgeEquiv X Y v) := by
      unfold catInfinityEdgeFunctor
      exact catInfinity_edgeEquiv_heq hsrc htgt _ v (Equiv.symm_apply_apply SSet.yonedaEquiv v.val)
    rwa [show catInfinity.edgeEquiv X Y v = f from Equiv.apply_symm_apply _ f] at h
  rw [mem_catInfinitySubcategory_edge_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ D.hom_cast hsrc htgt hF h,
    fun h ↦ ⟨(congrArg D.obj hsrc).mpr hX, (congrArg D.obj htgt).mpr hY, D.hom_cast hsrc.symm htgt.symm hF.symm h⟩⟩

/-- **HTT Definition 6.3.1.5(1).** A vertex of `largeCatInfinity.{u}` lies in `RTop` iff its
underlying quasicategory is an ∞-topos. -/
theorem mem_RTop_vertex_iff (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ RTop.{u}.obj (op ⦋0⦌) ↔ IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv x).1 :=
  mem_catInfinitySubcategory_vertex_iff RTopData.{u} x

/-- **HTT Definition 6.3.1.5(3).** An edge of `largeCatInfinity.{u}` lies in `RTop` iff its
endpoints are ∞-topoi and its underlying functor admits a left-exact left adjoint. -/
theorem mem_RTop_edge_iff (e : largeCatInfinity.{u} _⦋1⦌) :
    e ∈ RTop.{u}.obj (op ⦋1⦌) ↔
      IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1 ∧
      IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 ∧
      ∃ fL : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e)).1 ⟶
          (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e)).1,
        IsQuasicategoryLeftAdjoint fL (catInfinityEdgeFunctor e) ∧ IsLeftExact fL :=
  (mem_catInfinitySubcategory_edge_iff RTopData.{u} e).trans
    ⟨fun ⟨h0, h1, h⟩ ↦ ⟨h0, h1, h⟩, fun ⟨h0, h1, h⟩ ↦ ⟨h0, h1, h⟩⟩

private theorem mem_catInfinitySubcategory_LTopData_vertex_iff (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ (catInfinitySubcategory LTopData.{u}).obj (op ⦋0⦌) ↔ x ∈ LTop.{u}.obj (op ⦋0⦌) :=
  (mem_catInfinitySubcategory_vertex_iff LTopData.{u} x).trans (mem_LTop_vertex_iff x).symm

private theorem mem_catInfinitySubcategory_LTopData_edge_iff (e : largeCatInfinity.{u} _⦋1⦌) :
    e ∈ (catInfinitySubcategory LTopData.{u}).obj (op ⦋1⦌) ↔ e ∈ LTop.{u}.obj (op ⦋1⦌) := by
  rw [mem_LTop_edge_iff, mem_catInfinitySubcategory_edge_iff]
  exact ⟨fun ⟨h0, h1, h⟩ ↦ ⟨h0, h1, (LTopData_hom_iff h0 h1 _).1 h⟩,
    fun ⟨h0, h1, h⟩ ↦ ⟨h0, h1, (LTopData_hom_iff h0 h1 _).2 h⟩⟩

/-- **HTT Definition 6.3.1.5(1)–(2).** The subcategory of `largeCatInfinity.{u}` cut out by
`LTopData` (∞-topoi and left-exact functors preserving `u`-small colimits) is exactly `LTop.{u}`. -/
theorem catInfinitySubcategory_LTopData_eq_LTop :
    catInfinitySubcategory LTopData.{u} = LTop.{u} := by
  apply le_antisymm
  · intro d σ hσ
    obtain ⟨d⟩ := d
    induction d using SimplexCategory.rec with
    | _ m =>
      exact isVertexEdgeDetermined_LTop σ
        (fun i ↦ (mem_catInfinitySubcategory_LTopData_vertex_iff _).1
          ((catInfinitySubcategory LTopData.{u}).map _ hσ))
        (fun e ↦ (mem_catInfinitySubcategory_LTopData_edge_iff _).1
          ((catInfinitySubcategory LTopData.{u}).map _ hσ))
  · intro d σ hσ
    obtain ⟨d⟩ := d
    induction d using SimplexCategory.rec with
    | _ m =>
      exact isVertexEdgeDetermined_catInfinitySubcategory LTopData.{u} σ
        (fun i ↦ (mem_catInfinitySubcategory_LTopData_vertex_iff _).2 (LTop.{u}.map _ hσ))
        (fun e ↦ (mem_catInfinitySubcategory_LTopData_edge_iff _).2 (LTop.{u}.map _ hσ))

/-- **HTT Definition 6.3.1.5(2).** For ∞-topoi `X`, `Y`, the edge of `largeCatInfinity.{u}`
classifying a functor `f : X ⟶ Y` lies in `LTop` iff `f` preserves `u`-small colimits and is left
exact. -/
theorem mem_LTop_edgeEquiv_symm_iff {X Y : SmallQuasicategory.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X.1) (hY : IsInfinityTopos.{u, u + 1} Y.1) (f : X.1 ⟶ Y.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm f).val ∈ LTop.{u}.obj (op ⦋1⦌) ↔
      PresheafAmbient.PreservesSmallColimits.{u} f ∧ IsLeftExact f := by
  rw [← catInfinitySubcategory_LTopData_eq_LTop]
  exact mem_catInfinitySubcategory_edgeEquiv_symm_iff LTopData.{u} hX hY f

/-- **HTT Definition 6.3.1.5(3).** For ∞-topoi `X`, `Y`, the edge of `largeCatInfinity.{u}`
classifying a functor `f : X ⟶ Y` lies in `RTop` iff `f` admits a left-exact left adjoint. -/
theorem mem_RTop_edgeEquiv_symm_iff {X Y : SmallQuasicategory.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X.1) (hY : IsInfinityTopos.{u, u + 1} Y.1) (f : X.1 ⟶ Y.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm f).val ∈ RTop.{u}.obj (op ⦋1⦌) ↔
      ∃ fL : Y.1 ⟶ X.1, IsQuasicategoryLeftAdjoint fL f ∧ IsLeftExact fL :=
  mem_catInfinitySubcategory_edgeEquiv_symm_iff RTopData.{u} hX hY f

/-- The inverse image of a `GeometricMorphism` `f : GeometricMorphism.{u, u + 1} X Y` satisfies
`LTopData.hom`, so its classifying edge `Y ⟶ X` lies in `LTop.{u}` by
`mem_LTop_edgeEquiv_symm_iff`. -/
theorem GeometricMorphism.mem_LTopData_hom {X Y : SmallQuasicategory.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X.1 Y.1) :
    LTopData.{u}.hom f.targetTopos f.sourceTopos f.inverseImage := by
  let : X.1.Quasicategory := X.2
  let : Y.1.Quasicategory := Y.2
  exact ⟨fun c hc ↦ f.adjunction.isColimitDiagram_comp c hc, f.leftExact⟩

/-- The pushforward of a `GeometricMorphism` `f : GeometricMorphism.{u, u + 1} X Y` satisfies
`RTopData.hom`, so its classifying edge `X ⟶ Y` lies in `RTop.{u}` by
`mem_RTop_edgeEquiv_symm_iff`. -/
theorem GeometricMorphism.mem_RTopData_hom {X Y : SmallQuasicategory.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X.1 Y.1) :
    RTopData.{u}.hom f.sourceTopos f.targetTopos f.pushforward :=
  ⟨f.inverseImage, f.adjunction, f.leftExact⟩

end

end HigherToposTheory
