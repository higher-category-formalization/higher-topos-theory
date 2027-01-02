module

public import HigherToposTheory.Chapter1.EquivalenceCore
public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.CategoricalInverses
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# Homotopic and left-homotopic morphisms into ∞-categories

This module formalizes
[HTT Proposition 2.2.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=111)
(April 9, 2017, printed pp. 93–94, PDF pp. 111–112) and its surrounding characterizations of
homotopy between simplicial maps `f, g : K ⟶ C` into an ∞-category `C`:

- **Homotopic morphisms (`AreHomotopic f g`)**: `f` and `g` are equivalent when viewed as objects
  of the ∞-category `functorSimplicialSet K C` (HTT §2.2.5, p. 93). We show this coincides with
  equality of `SSet.functionSpaceIsoClass`, existence of an invertible 1-simplex in
  `functorSimplicialSet K C`, and belonging to the same path component (`π₀`) of the maximal Kan
  subcomplex `equivalenceCore (functorSimplicialSet K C)`.
- **Mapping cylinders & left-homotopic morphisms (`MappingCylinder K`, `AreLeftHomotopic f g`)**:
  a mapping cylinder for `K` in the Joyal model structure is a factorization
  `K ∐ K —[i₀, i₁]→ I —r→ K` of the fold map into a monomorphism followed by a categorical
  equivalence (`SimplicialMap.IsCategoricalEquivalence r`), and `f, g : K ⟶ C` are left-homotopic
  when `coprod.desc f g : K ∐ K ⟶ C` extends over some mapping cylinder `I` for `K`.
- **Product cylinders from contractible Kan complexes (`contractibleKanCylinder`)**: for any
  contractible Kan complex `S` (`[S.KanComplex]` and `IsWeaklyContractible S`) with two distinct
  vertices `x ≠ y`, the product `K ⊗ S` gives a mapping cylinder `K ∐ K ↣ K ⊗ S ⟶ K` for `K`
  (specializing to `coherentIsoCylinder K` for `S = SSet.coherentIso`).
- **HTT Proposition 2.2.5.7 (`areHomotopic_iff_areLeftHomotopic`)**: for every ∞-category `C` and
  arbitrary simplicial set `K`, `AreHomotopic f g ↔ AreLeftHomotopic f g`.
- **Arbitrary contractible Kan cylinder characterization**: for any contractible Kan complex `S`
  with distinct vertices `x ≠ y`, `AreHomotopic f g` iff `f ∐ g` extends over `K ⊗ S` (equivalently
  there exists `h : S ⟶ functorSimplicialSet K C` sending `x ↦ f` and `y ↦ g`).
- **Consequences (printed p. 94)**: `AreLeftHomotopic` is an equivalence relation on `K ⟶ C`
  respected by precomposition and postcomposition, and its quotient canonically identifies with the
  isomorphism classes of objects of `hFun(K, C)`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (exists_coherentCylinder_of_functionSpaceIsoClass_eq)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Comparison of Book and shared function-space vertex equivalences -/

/-- The Book vertex equivalence `(functorSimplicialSet K C) _⦋0⦌ ≃ (K ⟶ C)` is inverse to the
shared equivalence `SSet.functionSpaceVertexEquiv K C`. -/
theorem functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv
    (K C : SSet.{u}) (f : K ⟶ C) :
    (functorSimplicialSetVertexEquiv K C).symm f = SSet.functionSpaceVertexEquiv K C f := by
  apply (functorSimplicialSetVertexEquiv K C).injective
  rw [Equiv.apply_symm_apply]
  let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit
  have he : (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
      SSet.stdSimplex.isTerminalObj₀).inv = e.hom :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  simp only [functorSimplicialSetVertexEquiv, functorSimplicialSetSimplexEquiv,
    functorSimplicialSet, SSet.functionSpaceVertexEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, curryHomEquiv'_apply]
  change f = (ρ_ K).inv ≫ (𝟙 K ⊗ₘ e.inv) ≫
    uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      ((CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
        SSet.stdSimplex.isTerminalObj₀).inv ≫ curry' f)))
  rw [Equiv.symm_apply_apply, he, uncurry_natural_left]
  dsimp only [curry']
  rw [uncurry_curry, ← Category.assoc]
  have h1 : (𝟙 K ⊗ₘ e.inv) ≫ (K ◁ e.hom) = K ◁ (e.inv ≫ e.hom) := by
    rw [MonoidalCategory.id_tensorHom, ← MonoidalCategory.whiskerLeft_comp]
  rw [← Category.assoc, Category.assoc (ρ_ K).inv, h1, e.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-! ### Homotopic morphisms into an ∞-category (HTT §2.2.5, p. 93) -/

/-- Two simplicial maps `f, g : K ⟶ C` are **homotopic** (HTT §2.2.5, p. 93) if they are
equivalent when viewed as objects of `functorSimplicialSet K C`, i.e., isomorphic in its homotopy
category. -/
@[expose]
def AreHomotopic {K C : SSet.{u}} (f g : K ⟶ C) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K C).symm f) ≅
    SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K C).symm g))

/-- Two maps `f, g : K ⟶ C` are homotopic iff they represent the same isomorphism class
`SSet.functionSpaceIsoClass`. -/
theorem areHomotopic_iff_functionSpaceIsoClass_eq {K C : SSet.{u}} (f g : K ⟶ C) :
    AreHomotopic f g ↔ SSet.functionSpaceIsoClass f = SSet.functionSpaceIsoClass g := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨fun h ↦ Quotient.sound h, fun h ↦ Quotient.exact h⟩

theorem AreHomotopic.refl {K C : SSet.{u}} (f : K ⟶ C) : AreHomotopic f f :=
  ⟨Iso.refl _⟩

theorem AreHomotopic.symm {K C : SSet.{u}} {f g : K ⟶ C} (h : AreHomotopic f g) :
    AreHomotopic g f :=
  h.elim fun e ↦ ⟨e.symm⟩

theorem AreHomotopic.trans {K C : SSet.{u}} {f g h : K ⟶ C}
    (h₁ : AreHomotopic f g) (h₂ : AreHomotopic g h) : AreHomotopic f h :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁ ≪≫ e₂⟩

/-- Homotopy of morphisms is preserved by precomposition. -/
theorem AreHomotopic.comp_left {K L C : SSet.{u}} (u : K ⟶ L) {f g : L ⟶ C}
    (h : AreHomotopic f g) : AreHomotopic (u ≫ f) (u ≫ g) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  rw [← SSet.pre_functionSpaceIsoClass, ← SSet.pre_functionSpaceIsoClass, h]

/-- Homotopy of morphisms is preserved by postcomposition. -/
theorem AreHomotopic.comp_right {K C D : SSet.{u}} {f g : K ⟶ C} (v : C ⟶ D)
    (h : AreHomotopic f g) : AreHomotopic (f ≫ v) (g ≫ v) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  rw [← SSet.post_functionSpaceIsoClass, ← SSet.post_functionSpaceIsoClass, h]

/-- In an ∞-category `C`, two maps `f, g : K ⟶ C` are homotopic iff there is an equivalence edge
in `functorSimplicialSet K C` from `f` to `g`. -/
theorem areHomotopic_iff_exists_equivalenceEdge {K C : SSet.{u}} [C.Quasicategory]
    (f g : K ⟶ C) :
    AreHomotopic f g ↔
      ∃ e : (functorSimplicialSet K C) _⦋1⦌,
        (functorSimplicialSet K C).δ 1 e = (functorSimplicialSetVertexEquiv K C).symm f ∧
        (functorSimplicialSet K C).δ 0 e = (functorSimplicialSetVertexEquiv K C).symm g ∧
        IsIso (SSet.HomotopyCategory.homMk (Edge.mk' e)) := by
  have : (functorSimplicialSet K C).Quasicategory := functorSimplicialSet_quasicategory K C
  constructor
  · rintro ⟨iso⟩
    obtain ⟨k, hf, hg⟩ :=
      LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices iso
    let e := k.app (op ⦋1⦌) coherentIso.hom.edge
    refine ⟨e, ?_, ?_, ?_⟩
    · exact (coherentIso.hom.map k).src_eq.trans hf
    · exact (coherentIso.hom.map k).tgt_eq.trans hg
    · exact (isIso_homMk_iff_nonempty_invStruct _).2
        ⟨(coherentIso.invStructHom.map k).ofEq rfl⟩
  · rintro ⟨e, hsrc, htgt, hiso⟩
    let iso1 : HomotopyCategory.mk ((functorSimplicialSet K C).δ 1 e) ≅
        HomotopyCategory.mk ((functorSimplicialSet K C).δ 0 e) :=
      asIso (HomotopyCategory.homMk (Edge.mk' e))
    exact ⟨eqToIso (congrArg HomotopyCategory.mk hsrc.symm) ≪≫ iso1 ≪≫
      eqToIso (congrArg HomotopyCategory.mk htgt)⟩

/-! ### Path components of the maximal Kan subcomplex `equivalenceCore` -/

/-- Every 0-simplex of a simplicial set belongs to its equivalence core. -/
theorem vertex_mem_equivalenceCore {X : SSet.{u}} (x : X _⦋0⦌) :
    x ∈ (equivalenceCore X).obj (op ⦋0⦌) := by
  intro θ
  have hθ : θ = SimplexCategory.σ (0 : Fin 1) := by
    ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  subst hθ
  exact ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- Lift a 0-simplex of `X` to a 0-simplex of `equivalenceCore X`. -/
@[expose]
def equivalenceCoreVertex {X : SSet.{u}} (x : X _⦋0⦌) :
    (equivalenceCore X : SSet.{u}) _⦋0⦌ :=
  ⟨x, vertex_mem_equivalenceCore x⟩

/-- Two vertices of an ∞-category `X` are isomorphic in `HomotopyCategory X` iff they belong to
the same path component (`π₀`) of the maximal Kan subcomplex `equivalenceCore X` (key step in the
proof of HTT Proposition 2.2.5.7, printed p. 93). -/
theorem nonempty_iso_homotopyCategory_iff_π₀_equivalenceCore {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) ↔
      π₀.mk (equivalenceCoreVertex x) = π₀.mk (equivalenceCoreVertex y) := by
  constructor
  · rintro ⟨iso⟩
    obtain ⟨k, hx, hy⟩ :=
      LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices iso
    have : (SSet.coherentIso.{u}).KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
      (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j
        (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
    let kCore : SSet.coherentIso.{u} ⟶ (equivalenceCore X : SSet.{u}) :=
      (equivalenceCoreLiftEquiv SSet.coherentIso.{u} X).symm k
    have hkCore : kCore ≫ (equivalenceCore X).ι = k :=
      (equivalenceCoreLiftEquiv SSet.coherentIso.{u} X).apply_symm_apply k
    let eCore := Edge.mk' (kCore.app (op ⦋1⦌) coherentIso.hom.edge)
    have hsrc : (equivalenceCore X : SSet.{u}).δ 1 (kCore.app (op ⦋1⦌) coherentIso.hom.edge) =
        equivalenceCoreVertex x := by
      apply Subtype.ext
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hkCore (op ⦋0⦌))
        coherentIso.x₀
      have hsrc' : (equivalenceCore X : SSet.{u}).δ 1 (kCore.app (op ⦋1⦌) coherentIso.hom.edge) =
          kCore.app (op ⦋0⦌) coherentIso.x₀ :=
        (coherentIso.hom.map kCore).src_eq
      rw [hsrc']
      exact h2.trans hx
    have htgt : (equivalenceCore X : SSet.{u}).δ 0 (kCore.app (op ⦋1⦌) coherentIso.hom.edge) =
        equivalenceCoreVertex y := by
      apply Subtype.ext
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hkCore (op ⦋0⦌))
        coherentIso.x₁
      have htgt' : (equivalenceCore X : SSet.{u}).δ 0 (kCore.app (op ⦋1⦌) coherentIso.hom.edge) =
          kCore.app (op ⦋0⦌) coherentIso.x₁ :=
        (coherentIso.hom.map kCore).tgt_eq
      rw [htgt']
      exact h2.trans hy
    rw [← hsrc, ← htgt]
    exact π₀.sound eCore
  · intro hπ
    let Φ : (equivalenceCore X : SSet.{u}).π₀ → (hoFunctor ⋙ isomorphismClasses).obj X :=
      π₀.lift (fun v ↦ Quotient.mk _ (HomotopyCategory.mk v.1)) fun v₀ v₁ e ↦ by
        have hiso : IsIso (HomotopyCategory.homMk (Edge.mk' e.edge.1)) :=
          (isGreatest_equivalences_equivalenceCore X).1 e.edge
        have hsrc : X.δ 1 e.edge.1 = v₀.1 := congrArg Subtype.val e.src_eq
        have htgt : X.δ 0 e.edge.1 = v₁.1 := congrArg Subtype.val e.tgt_eq
        exact Quotient.sound ⟨eqToIso (congrArg HomotopyCategory.mk hsrc.symm) ≪≫
          asIso (HomotopyCategory.homMk (Edge.mk' e.edge.1)) ≪≫
          eqToIso (congrArg HomotopyCategory.mk htgt)⟩
    have hq : Φ (π₀.mk (equivalenceCoreVertex x)) = Φ (π₀.mk (equivalenceCoreVertex y)) :=
      congrArg Φ hπ
    exact Quotient.exact hq

/-- In an ∞-category `C`, two maps `f, g : K ⟶ C` are homotopic iff they belong to the same path
component of the maximal Kan subcomplex `equivalenceCore (functorSimplicialSet K C)`. -/
theorem areHomotopic_iff_same_component_equivalenceCore {K C : SSet.{u}} [C.Quasicategory]
    (f g : K ⟶ C) :
    AreHomotopic f g ↔
      π₀.mk (equivalenceCoreVertex ((functorSimplicialSetVertexEquiv K C).symm f)) =
        π₀.mk (equivalenceCoreVertex ((functorSimplicialSetVertexEquiv K C).symm g)) := by
  have : (functorSimplicialSet K C).Quasicategory := functorSimplicialSet_quasicategory K C
  exact nonempty_iso_homotopyCategory_iff_π₀_equivalenceCore _ _

/-! ### Mapping cylinders in the Joyal model structure and left-homotopic morphisms -/

/-- A **mapping cylinder** for a simplicial set `K` in the Joyal model structure (HTT §2.2.5,
p. 93): a factorization of the fold map `K ∐ K ⟶ K` as a cofibration (monomorphism)
`coprod.desc i₀ i₁ : K ∐ K ⟶ obj` followed by a categorical equivalence `r : obj ⟶ K`. -/
structure MappingCylinder (K : SSet.{u}) where
  obj : SSet.{u}
  i₀ : K ⟶ obj
  i₁ : K ⟶ obj
  r : obj ⟶ K
  i₀_comp_r : i₀ ≫ r = 𝟙 K
  i₁_comp_r : i₁ ≫ r = 𝟙 K
  mono_desc : Mono (coprod.desc i₀ i₁)
  isCategoricalEquivalence_r : SimplicialMap.IsCategoricalEquivalence r

/-- Both cylinder inclusions `i₀, i₁ : K ⟶ I` of a mapping cylinder are categorical
equivalences (by two-out-of-three from `i₀ ≫ r = 𝟙 K` and `i₁ ≫ r = 𝟙 K`). -/
theorem MappingCylinder.isCategoricalEquivalence_i₀ {K : SSet.{u}} (I : MappingCylinder K) :
    SimplicialMap.IsCategoricalEquivalence I.i₀ :=
  SimplicialMap.IsCategoricalEquivalence.of_postcomp I.isCategoricalEquivalence_r
    (by rw [I.i₀_comp_r]; exact SimplicialMap.IsCategoricalEquivalence.id K)

theorem MappingCylinder.isCategoricalEquivalence_i₁ {K : SSet.{u}} (I : MappingCylinder K) :
    SimplicialMap.IsCategoricalEquivalence I.i₁ :=
  SimplicialMap.IsCategoricalEquivalence.of_postcomp I.isCategoricalEquivalence_r
    (by rw [I.i₁_comp_r]; exact SimplicialMap.IsCategoricalEquivalence.id K)

/-- Two simplicial maps `f, g : K ⟶ C` are **left-homotopic** (HTT §2.2.5, p. 93) if
`f ∐ g : K ∐ K ⟶ C` extends over some mapping cylinder `I` for `K`. -/
@[expose]
def AreLeftHomotopic {K C : SSet.{u}} (f g : K ⟶ C) : Prop :=
  ∃ (I : MappingCylinder K) (H : I.obj ⟶ C), I.i₀ ≫ H = f ∧ I.i₁ ≫ H = g

/-- Equivalent formulation of `AreLeftHomotopic` via `coprod.desc f g : K ∐ K ⟶ C`. -/
theorem areLeftHomotopic_iff_coprod_desc {K C : SSet.{u}} (f g : K ⟶ C) :
    AreLeftHomotopic f g ↔
      ∃ (I : MappingCylinder K) (H : I.obj ⟶ C), coprod.desc I.i₀ I.i₁ ≫ H = coprod.desc f g := by
  constructor
  · rintro ⟨I, H, h₀, h₁⟩
    refine ⟨I, H, ?_⟩
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc, h₀]
    · rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc, h₁]
  · rintro ⟨I, H, h⟩
    refine ⟨I, H, ?_, ?_⟩
    · have := congrArg (coprod.inl ≫ ·) h
      simpa only [Category.assoc, coprod.inl_desc_assoc, coprod.inl_desc] using this
    · have := congrArg (coprod.inr ≫ ·) h
      simpa only [Category.assoc, coprod.inr_desc_assoc, coprod.inr_desc] using this

/-! ### Product mapping cylinders from contractible Kan complexes -/

/-- A Kan complex `S` is weakly contractible iff `S ⟶ Δ[0]` is a trivial Kan fibration. -/
theorem trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex
    (S : SSet.{u}) [S.KanComplex] :
    trivialKanFibrations (SSet.stdSimplex.isTerminalObj₀.from S) ↔ IsWeaklyContractible S := by
  constructor
  · intro htriv
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
    rw [IsWeaklyContractible]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htriv)
  · intro hwc
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    have hfib : HomotopicalAlgebra.Fibration (SSet.stdSimplex.isTerminalObj₀.from S) := by
      have hterm : HomotopicalAlgebra.Fibration (terminal.from S) :=
        (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (terminal.from S) terminalIsTerminal).1
          inferInstance
      let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
        SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
      have hfac : SSet.stdSimplex.isTerminalObj₀.from S = terminal.from S ≫ e.inv :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hfac]
      infer_instance
    exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences _ hwc

/-- For any simplicial set `K` and any contractible Kan complex `S`, the first projection
`fst K S : K ⊗ S ⟶ K` is a trivial Kan fibration. -/
theorem trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible
    (K S : SSet.{u}) [S.KanComplex] (hS : IsWeaklyContractible S) :
    trivialKanFibrations (fst K S) := by
  have htriv : (monomorphisms SSet.{u}).rlp (SSet.stdSimplex.isTerminalObj₀.from S) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex S).2 hS
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct K S) SSet.stdSimplex.isTerminalObj₀).flip htriv

/-- Helper: given distinct vertices `x ≠ y` of a simplicial set `S`, the induced map
`K ⨿ K ⟶ K ⊗ S` sending the two summands to `K × {x}` and `K × {y}` is a monomorphism. -/
theorem mono_coprod_desc_const_endpoints (K S : SSet.{u}) {x y : S _⦋0⦌} (hxy : x ≠ y) :
    Mono (coprod.desc (lift (𝟙 K) (SSet.const x)) (lift (𝟙 K) (SSet.const y))) := by
  let f : K ⨿ K ⟶ K ⊗ S := coprod.desc (lift (𝟙 K) (SSet.const x)) (lift (𝟙 K) (SSet.const y))
  have hcomp_app : ∀ (d : SimplexCategoryᵒᵖ),
      Function.Injective (f.app d) := by
    intro d
    let c := ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d).mapCocone
      (Limits.colimit.cocone (pair K K))
    have hc : Limits.IsColimit c :=
      Limits.isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
        (Limits.colimit.isColimit (pair K K))
    have hsurj : ∀ u : (K ⨿ K).obj d,
        (∃ a : K.obj d, u = (coprod.inl : K ⟶ K ⨿ K).app d a) ∨
        (∃ b : K.obj d, u = (coprod.inr : K ⟶ K ⨿ K).app d b) := by
      intro u
      have hjoint := Limits.Types.jointly_surjective_of_isColimit hc u
      rcases hjoint with ⟨⟨j⟩, a, rfl⟩
      cases j with
      | left => exact Or.inl ⟨a, rfl⟩
      | right => exact Or.inr ⟨a, rfl⟩
    have hf_inl : ∀ a : K.obj d,
        f.app d ((coprod.inl : K ⟶ K ⨿ K).app d a) =
          (a, S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) := by
      intro a
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc
        (lift (𝟙 K) (SSet.const x)) (lift (𝟙 K) (SSet.const y))) d) a
      exact h
    have hf_inr : ∀ b : K.obj d,
        f.app d ((coprod.inr : K ⟶ K ⨿ K).app d b) =
          (b, S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y) := by
      intro b
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc
        (lift (𝟙 K) (SSet.const x)) (lift (𝟙 K) (SSet.const y))) d) b
      exact h
    have hconst_ne : S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x ≠
        S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y := by
      intro heq
      have hback := congrArg (S.map (SimplexCategory.const ⦋0⦌ d.unop 0).op) heq
      rw [← CategoryTheory.types_comp_apply, ← Functor.map_comp,
        ← CategoryTheory.types_comp_apply, ← Functor.map_comp] at hback
      have hid : (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫
          (SimplexCategory.const ⦋0⦌ d.unop 0).op = 𝟙 (op ⦋0⦌) := by
        rw [← op_comp]
        congr 1
        ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      rw [hid, S.map_id] at hback
      exact hxy hback
    intro u₁ u₂ hu
    rcases hsurj u₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;> rcases hsurj u₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    · rw [hf_inl, hf_inl] at hu
      exact congrArg _ (congrArg Prod.fst hu)
    · rw [hf_inl, hf_inr] at hu
      exact absurd (congrArg Prod.snd hu) hconst_ne
    · rw [hf_inr, hf_inl] at hu
      exact absurd (congrArg Prod.snd hu).symm hconst_ne
    · rw [hf_inr, hf_inr] at hu
      exact congrArg _ (congrArg Prod.fst hu)
  have : ∀ d : SimplexCategoryᵒᵖ, Mono (f.app d) := fun d ↦
    (CategoryTheory.mono_iff_injective (f.app d)).2 (hcomp_app d)
  exact NatTrans.mono_of_mono_app f

/-- **Product mapping cylinder from any contractible Kan complex (HTT §2.2.5, proof of Prop 2.2.5.7).**
Given any contractible Kan complex `S` containing two distinct vertices `x ≠ y`, the inclusion
`K ∐ K ≃ K × {x, y} ⊆ K × S` exhibits `K ⊗ S` as a mapping cylinder for `K`. -/
@[expose]
def contractibleKanCylinder (K S : SSet.{u}) [S.KanComplex] (hS : IsWeaklyContractible S)
    (x y : S _⦋0⦌) (hxy : x ≠ y) : MappingCylinder K where
  obj := K ⊗ S
  i₀ := lift (𝟙 K) (SSet.const x)
  i₁ := lift (𝟙 K) (SSet.const y)
  r := fst K S
  i₀_comp_r := lift_fst _ _
  i₁_comp_r := lift_fst _ _
  mono_desc := mono_coprod_desc_const_endpoints K S hxy
  isCategoricalEquivalence_r := by
    have htriv := trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible K S hS
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
    exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (SSet.categoricalEquivalence_of_rlp_monomorphisms htriv)

/-- The free-living isomorphism `SSet.coherentIso` is a contractible Kan complex with distinct
endpoints `x₀ ≠ x₁`. -/
theorem coherentIso_kanComplex : (SSet.coherentIso.{u}).KanComplex :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))

theorem coherentIso_isWeaklyContractible : IsWeaklyContractible SSet.coherentIso.{u} := by
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  apply (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).1
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  let e : (⊤_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
    terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have hfac : SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u} =
      terminal.from SSet.coherentIso.{u} ≫ e.hom :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfac]
  exact ((monomorphisms SSet.{u}).rlp.comp_mem _ _
    (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j hj)
    (MorphismProperty.of_isIso _ _)) i hi

theorem coherentIso_x₀_ne_x₁ : SSet.coherentIso.x₀.{u} ≠ SSet.coherentIso.x₁.{u} := by
  intro h
  exact Bool.false_ne_true (congrArg (fun v : SSet.coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) h)

/-- The canonical coherent-interval mapping cylinder `K ∐ K ↣ K ⊗ coherentIso ⟶ K`. -/
@[expose]
def coherentIsoCylinder (K : SSet.{u}) : MappingCylinder K :=
  letI : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  contractibleKanCylinder K SSet.coherentIso.{u} coherentIso_isWeaklyContractible
    SSet.coherentIso.x₀ SSet.coherentIso.x₁ coherentIso_x₀_ne_x₁

/-! ### HTT Proposition 2.2.5.7 -/

/-- **HTT Proposition 2.2.5.7 (April 9, 2017, printed p. 93, PDF p. 111).**
Let `C` be an ∞-category and `K` an arbitrary simplicial set. Two morphisms `f, g : K ⟶ C` are
homotopic (equivalent as objects of `Fun(K, C)`) if and only if they are left-homotopic (their
copairing `f ∐ g : K ∐ K ⟶ C` extends over some mapping cylinder for `K`). -/
theorem areHomotopic_iff_areLeftHomotopic {K C : SSet.{u}} [C.Quasicategory] (f g : K ⟶ C) :
    AreHomotopic f g ↔ AreLeftHomotopic f g := by
  constructor
  · intro h
    rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
    exact ⟨coherentIsoCylinder K, H, h₀, h₁⟩
  · rintro ⟨I, H, h₀, h₁⟩
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    have hr : SSet.categoricalEquivalences I.r :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences I.r).1
        I.isCategoricalEquivalence_r
    obtain ⟨z, hz⟩ := (hr C).surjective (SSet.functionSpaceIsoClass H)
    obtain ⟨u, rfl⟩ := SSet.functionSpaceIsoClass_surjective K C z
    rw [SSet.pre_functionSpaceIsoClass] at hz
    have hpre : ∀ (j : K ⟶ I.obj), j ≫ I.r = 𝟙 K →
        SSet.functionSpaceIsoClass (j ≫ H) = SSet.functionSpaceIsoClass u := by
      intro j hj
      calc SSet.functionSpaceIsoClass (j ≫ H)
          = (hoFunctor ⋙ isomorphismClasses).map ((pre j).app C)
              (SSet.functionSpaceIsoClass H) := (SSet.pre_functionSpaceIsoClass j H).symm
        _ = (hoFunctor ⋙ isomorphismClasses).map ((pre j).app C)
              (SSet.functionSpaceIsoClass (I.r ≫ u)) := by rw [← hz]
        _ = SSet.functionSpaceIsoClass (j ≫ I.r ≫ u) := SSet.pre_functionSpaceIsoClass j (I.r ≫ u)
        _ = SSet.functionSpaceIsoClass u := by rw [← Category.assoc, hj, Category.id_comp]
    rw [← h₀, ← h₁, hpre I.i₀ I.i₀_comp_r, hpre I.i₁ I.i₁_comp_r]

/-- Helper: given any simplicial set `S` with two distinct vertices `x ≠ y`, there is a map
`φ : S ⟶ SSet.coherentIso` sending `x ↦ x₀` and `y ↦ x₁`. -/
private theorem exists_map_to_coherentIso_of_ne {S : SSet.{u}} {x y : S _⦋0⦌} (hxy : x ≠ y) :
    ∃ φ : S ⟶ SSet.coherentIso.{u},
      φ.app (op ⦋0⦌) x = SSet.coherentIso.x₀ ∧ φ.app (op ⦋0⦌) y = SSet.coherentIso.x₁ := by
  let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ S :=
    coprod.desc (SSet.const x) (SSet.const y)
  have hi_mono : Mono i := by
    have h1 := mono_coprod_desc_const_endpoints (Δ[0] : SSet.{u}) S hxy
    have heq : coprod.desc (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const x))
        (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const y)) ≫ snd Δ[0] S = i := by
      apply coprod.hom_ext
      · rw [← Category.assoc, coprod.inl_desc, lift_snd, coprod.inl_desc]
      · rw [← Category.assoc, coprod.inr_desc, lift_snd, coprod.inr_desc]
    have : IsIso (snd (Δ[0] : SSet.{u}) S) := by
      refine ⟨⟨lift (SSet.stdSimplex.isTerminalObj₀.from S) (𝟙 S), ?_, ?_⟩⟩
      · apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
      · rw [lift_snd]
    rw [← heq]
    exact mono_comp _ _
  let f : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ SSet.coherentIso.{u} :=
    coprod.desc (SSet.const SSet.coherentIso.x₀) (SSet.const SSet.coherentIso.x₁)
  have hsq : CommSq f i (terminal.from SSet.coherentIso.{u}) (terminal.from S) :=
    ⟨terminal.hom_ext _ _⟩
  have := SSet.coherentIso.rlp_terminal_from i hi_mono
  refine ⟨hsq.lift, ?_, ?_⟩
  · have h0 := congrArg (coprod.inl ≫ ·) hsq.fac_left
    simp only [i, f, coprod.inl_desc_assoc, coprod.inl_desc] at h0
    have hpt := congrArg SSet.yonedaEquiv h0
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hpt
  · have h1 := congrArg (coprod.inr ≫ ·) hsq.fac_left
    simp only [i, f, coprod.inr_desc_assoc, coprod.inr_desc] at h1
    have hpt := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hpt

/-- **Arbitrary contractible Kan cylinder characterization (proof of HTT Prop 2.2.5.7, p. 93).**
For any contractible Kan complex `S` with distinct vertices `x ≠ y`, two maps `f, g : K ⟶ C` into
an ∞-category `C` are homotopic iff `f ∐ g` extends over the mapping cylinder `K ⊗ S`. -/
theorem areHomotopic_iff_exists_contractibleKanCylinder_hom
    {K C S : SSet.{u}} [C.Quasicategory] [S.KanComplex] (hS : IsWeaklyContractible S)
    {x y : S _⦋0⦌} (hxy : x ≠ y) (f g : K ⟶ C) :
    AreHomotopic f g ↔
      ∃ H : K ⊗ S ⟶ C,
        lift (𝟙 K) (SSet.const x) ≫ H = f ∧ lift (𝟙 K) (SSet.const y) ≫ H = g := by
  constructor
  · intro h
    rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h
    obtain ⟨H₀, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
    obtain ⟨φ, hφx, hφy⟩ := exists_map_to_coherentIso_of_ne hxy
    refine ⟨(K ◁ φ) ≫ H₀, ?_, ?_⟩
    · have hl : lift (𝟙 K) (SSet.const x) ≫ (K ◁ φ) =
          lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
          rw [SSet.const_comp, hφx]
      rw [← Category.assoc, hl, h₀]
    · have hl : lift (𝟙 K) (SSet.const y) ≫ (K ◁ φ) =
          lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
          rw [SSet.const_comp, hφy]
      rw [← Category.assoc, hl, h₁]
  · rintro ⟨H, h₀, h₁⟩
    exact (areHomotopic_iff_areLeftHomotopic f g).2
      ⟨contractibleKanCylinder K S hS x y hxy, H, h₀, h₁⟩

/-- A homotopy on a simplicial subcomplex extends along a monomorphism with
the original ambient map as its source and the prescribed restriction at its target. -/
theorem AreHomotopic.exists_extension_of_mono {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (q : B ⟶ C) {b : A ⟶ C} (h : AreHomotopic (i ≫ q) b) :
    ∃ q' : B ⟶ C, i ≫ q' = b ∧ AreHomotopic q q' := by
  let j := SSet.coherentIso.{u}
  let : j.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  obtain ⟨L, hL, hr⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono
    i q H h₀
  let q' := lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ L
  refine ⟨q', ?_, (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨L, hL, rfl⟩⟩
  have hi : i ≫ lift (𝟙 B) (SSet.const coherentIso.x₁) =
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ (i ▷ j) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_whiskerRight,
      Category.comp_id, Category.id_comp, SSet.comp_const]
  rw [← Category.assoc, hi, Category.assoc, hr, h₁]

/-- **Adjoint form of HTT Proposition 2.2.5.7 (p. 93).** For any contractible Kan complex `S` with
distinct vertices `x ≠ y`, two maps `f, g : K ⟶ C` into an ∞-category `C` are homotopic iff there
exists a map `h : S ⟶ functorSimplicialSet K C` sending `x ↦ f` and `y ↦ g`. -/
theorem areHomotopic_iff_exists_contractibleKan_hom
    {K C S : SSet.{u}} [C.Quasicategory] [S.KanComplex] (hS : IsWeaklyContractible S)
    {x y : S _⦋0⦌} (hxy : x ≠ y) (f g : K ⟶ C) :
    AreHomotopic f g ↔
      ∃ h : S ⟶ functorSimplicialSet K C,
        h.app (op ⦋0⦌) x = (functorSimplicialSetVertexEquiv K C).symm f ∧
        h.app (op ⦋0⦌) y = (functorSimplicialSetVertexEquiv K C).symm g := by
  rw [areHomotopic_iff_exists_contractibleKanCylinder_hom hS hxy f g]
  have endpoint : ∀ (h : S ⟶ (ihom K).obj C) (v : S _⦋0⦌) (a : K ⟶ C),
      (lift (𝟙 K) (SSet.const v) ≫ uncurry h = a) ↔
        h.app (op ⦋0⦌) v = (functorSimplicialSetVertexEquiv K C).symm a := by
    intro h v a
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    have hcomp : lift (𝟙 K) (SSet.const v) ≫ uncurry h =
        (SSet.functionSpaceVertexEquiv K C).symm (h.app (op ⦋0⦌) v) := by
      let zero := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
      let atZero : K ⟶ K ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 K) (SSet.const zero)
      let vi : (Δ[0] : SSet.{u}) ⟶ S := SSet.const v
      have hs : atZero ≫ (K ◁ vi) = lift (𝟙 K) (SSet.const v) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [atZero]
        · simp [atZero, vi, SSet.comp_const]
      have hvi : vi ≫ h = SSet.yonedaEquiv.symm (h.app (op ⦋0⦌) v) := by
        rw [show vi = SSet.yonedaEquiv.symm v from (SSet.yonedaEquiv_symm_zero v).symm,
          SSet.yonedaEquiv_symm_comp]
      rw [← hs, Category.assoc, ← uncurry_natural_left, hvi]
      let b := (SSet.functionSpaceVertexEquiv K C).symm (h.app (op ⦋0⦌) v)
      have hb : SSet.functionSpaceVertexEquiv K C b = h.app (op ⦋0⦌) v :=
        (SSet.functionSpaceVertexEquiv K C).apply_symm_apply _
      rw [← hb]
      have hpt := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint b
        (Δ[0] : SSet.{u})
      rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hpt
      change atZero ≫ uncurry (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint b) = b
      rw [hpt, lift_fst_assoc, Category.id_comp]
    rw [hcomp]
    exact ⟨fun eq ↦ by rw [← eq, Equiv.apply_symm_apply], fun eq ↦ by rw [eq, Equiv.symm_apply_apply]⟩
  constructor
  · rintro ⟨H, h₀, h₁⟩
    refine ⟨curry H, ?_, ?_⟩
    · exact (endpoint (curry H) x f).1 (by rwa [uncurry_curry])
    · exact (endpoint (curry H) y g).1 (by rwa [uncurry_curry])
  · rintro ⟨h, hx, hy⟩
    exact ⟨uncurry h, (endpoint h x f).2 hx, (endpoint h y g).2 hy⟩

/-! ### Equivalence relation and homotopy classes of maps (HTT §2.2.5, p. 94) -/

/-- For an ∞-category `C`, left homotopy is an equivalence relation on `K ⟶ C` (immediate from
HTT Proposition 2.2.5.7). -/
theorem equivalence_areLeftHomotopic (K C : SSet.{u}) [C.Quasicategory] :
    Equivalence (AreLeftHomotopic (K := K) (C := C)) :=
  { refl := fun f ↦ (areHomotopic_iff_areLeftHomotopic f f).1 (AreHomotopic.refl f)
    symm := fun h ↦ (areHomotopic_iff_areLeftHomotopic _ _).1
      ((areHomotopic_iff_areLeftHomotopic _ _).2 h).symm
    trans := fun h₁ h₂ ↦ (areHomotopic_iff_areLeftHomotopic _ _).1
      (((areHomotopic_iff_areLeftHomotopic _ _).2 h₁).trans
        ((areHomotopic_iff_areLeftHomotopic _ _).2 h₂)) }

/-- The setoid of left-homotopic maps `K ⟶ C` into an ∞-category `C`. -/
@[expose]
def leftHomotopySetoid (K C : SSet.{u}) [C.Quasicategory] : Setoid (K ⟶ C) :=
  ⟨AreLeftHomotopic, equivalence_areLeftHomotopic K C⟩

/-- Left homotopy is preserved by precomposition (for maps into an ∞-category) and unconditionally
by postcomposition (for arbitrary simplicial sets). -/
theorem AreLeftHomotopic.comp_left {K L C : SSet.{u}} [C.Quasicategory] (u : K ⟶ L)
    {f g : L ⟶ C} (h : AreLeftHomotopic f g) : AreLeftHomotopic (u ≫ f) (u ≫ g) :=
  (areHomotopic_iff_areLeftHomotopic _ _).1
    (((areHomotopic_iff_areLeftHomotopic f g).2 h).comp_left u)

theorem AreLeftHomotopic.comp_right {K C D : SSet.{u}}
    {f g : K ⟶ C} (v : C ⟶ D) (h : AreLeftHomotopic f g) : AreLeftHomotopic (f ≫ v) (g ≫ v) := by
  rcases h with ⟨I, H, h₀, h₁⟩
  exact ⟨I, H ≫ v, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁]⟩

/-- **HTT §2.2.5 (p. 94).** Left-homotopy classes of morphisms `K ⟶ C` into an ∞-category `C`
biject canonically with isomorphism classes of objects in `hFun(K, C)`. -/
def leftHomotopyClassesEquivIsoClasses (K C : SSet.{u}) [C.Quasicategory] :
    Quotient (leftHomotopySetoid K C) ≃
      (hoFunctor ⋙ isomorphismClasses).obj (functorSimplicialSet K C) :=
  Equiv.ofBijective
    (Quotient.lift (SSet.functionSpaceIsoClass (A := K) (B := C)) fun f g h ↦
      (areHomotopic_iff_functionSpaceIsoClass_eq f g).1
        ((areHomotopic_iff_areLeftHomotopic f g).2 h))
    ⟨fun x y hxy ↦ Quotient.inductionOn₂ x y (fun f g h ↦
        Quotient.sound ((areHomotopic_iff_areLeftHomotopic f g).1
          ((areHomotopic_iff_functionSpaceIsoClass_eq f g).2 h))) hxy,
     fun z ↦ by
      obtain ⟨f, rfl⟩ := SSet.functionSpaceIsoClass_surjective K C z
      exact ⟨Quotient.mk _ f, rfl⟩⟩

@[simp]
theorem leftHomotopyClassesEquivIsoClasses_mk {K C : SSet.{u}} [C.Quasicategory] (f : K ⟶ C) :
    leftHomotopyClassesEquivIsoClasses K C (Quotient.mk (leftHomotopySetoid K C) f) =
      SSet.functionSpaceIsoClass f := by rfl

/-- Currying preserves and reflects left-homotopy of morphisms into an ∞-category `C`. -/
theorem areLeftHomotopic_curry_iff {K X C : SSet.{u}} [C.Quasicategory] (f g : K ⊗ X ⟶ C) :
    AreLeftHomotopic (C := functorSimplicialSet K C) (curry f) (curry g) ↔
      AreLeftHomotopic f g := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  dsimp only [functorSimplicialSet]
  rw [← areHomotopic_iff_areLeftHomotopic f g,
    ← areHomotopic_iff_areLeftHomotopic (C := (ihom K).obj C) (curry f) (curry g)]
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  rw [areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
      coherentIso_x₀_ne_x₁,
    areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
      coherentIso_x₀_ne_x₁]
  let σ : (K ⊗ X) ⊗ SSet.coherentIso.{u} ≅ K ⊗ (X ⊗ SSet.coherentIso.{u}) :=
    { hom := lift (fst (K ⊗ X) _ ≫ fst K X) (lift (fst (K ⊗ X) _ ≫ snd K X) (snd (K ⊗ X) _))
      inv := lift (lift (fst K _) (snd K _ ≫ fst X _)) (snd K _ ≫ snd X _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> simp
        · simp
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp }
  have hσ_ep : ∀ (v : SSet.coherentIso.{u} _⦋0⦌),
      (K ◁ lift (𝟙 X) (SSet.const v)) ≫ σ.inv = lift (𝟙 (K ⊗ X)) (SSet.const v) := by
    intro v
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [σ]
    · simp [σ, SSet.comp_const]
  have hσ_ep' : ∀ (v : SSet.coherentIso.{u} _⦋0⦌),
      lift (𝟙 (K ⊗ X)) (SSet.const v) ≫ σ.hom = K ◁ lift (𝟙 X) (SSet.const v) := by
    intro v
    rw [← hσ_ep v, Category.assoc, σ.inv_hom_id, Category.comp_id]
  constructor
  · rintro ⟨H, h₀, h₁⟩
    refine ⟨σ.hom ≫ uncurry H, ?_, ?_⟩
    · rw [← Category.assoc, hσ_ep', ← uncurry_natural_left, h₀, uncurry_curry]
    · rw [← Category.assoc, hσ_ep', ← uncurry_natural_left, h₁, uncurry_curry]
  · rintro ⟨H, h₀, h₁⟩
    refine ⟨curry (σ.inv ≫ H), ?_, ?_⟩
    · apply ((ihom.adjunction K).homEquiv _ _).symm.injective
      change uncurry _ = uncurry _
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, hσ_ep, h₀]
    · apply ((ihom.adjunction K).homEquiv _ _).symm.injective
      change uncurry _ = uncurry _
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, hσ_ep, h₁]

/-- **Exponential bijection on left-homotopy classes (HTT §2.2.5, printed p. 94).**
For any simplicial sets `K, X` and any ∞-category `C`, left-homotopy classes of maps `K ⊗ X ⟶ C`
correspond canonically to left-homotopy classes of maps `X ⟶ Fun(K, C)`. -/
def leftHomotopyClasses_curryEquiv (K X C : SSet.{u}) [C.Quasicategory] :
    letI : (functorSimplicialSet K C).Quasicategory := functorSimplicialSet_quasicategory K C
    Quotient (leftHomotopySetoid (K ⊗ X) C) ≃
      Quotient (leftHomotopySetoid X (functorSimplicialSet K C)) :=
  letI : (functorSimplicialSet K C).Quasicategory := functorSimplicialSet_quasicategory K C
  Equiv.ofBijective
    (Quotient.lift (fun f : K ⊗ X ⟶ C ↦ Quotient.mk (leftHomotopySetoid X _) (curry f))
      fun f g h ↦ Quotient.sound ((areLeftHomotopic_curry_iff f g).2 h))
    ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun f g h ↦
        Quotient.sound ((areLeftHomotopic_curry_iff f g).1 (Quotient.exact h))) hab,
     fun b ↦ Quotient.inductionOn b fun u ↦
        ⟨Quotient.mk _ (uncurry u),
          congrArg (Quotient.mk (leftHomotopySetoid X (functorSimplicialSet K C)))
            (curry_uncurry u)⟩⟩

@[simp]
theorem leftHomotopyClasses_curryEquiv_mk {K X C : SSet.{u}} [C.Quasicategory] (f : K ⊗ X ⟶ C) :
    letI : (functorSimplicialSet K C).Quasicategory := functorSimplicialSet_quasicategory K C
    leftHomotopyClasses_curryEquiv K X C (Quotient.mk (leftHomotopySetoid (K ⊗ X) C) f) =
      Quotient.mk (leftHomotopySetoid X (functorSimplicialSet K C)) (curry f) := by rfl

end

end HigherToposTheory
