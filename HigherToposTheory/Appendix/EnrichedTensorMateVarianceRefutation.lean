module

public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.TrivialModelStructure
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedQuillenEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.DerivedEnrichedQuillenEquivalences
public import LeanFormalizations.Quasicategories.ExInfinity
public import Mathlib.Order.Category.PartOrd

import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.SubdivisionAnodyne
import LeanFormalizations.Quasicategories.SubdivisionLastVertexEquivalence
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Order.Antisymmetrization

/-!
# Refutation of the printed tensor-mate direction in HTT Remark A.3.1.9 and Proposition A.3.1.10

The construction at the end of [HTT §A.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=872)
(April 9, 2017, printed p. 854) and the displayed arrow in
[HTT Remark A.3.1.9 and Proposition A.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873)
(printed p. 855) state that for a Quillen adjunction `F ⊣ G` between `S`-enriched model categories
where `G` (but not `F`) is an `S`-enriched functor, one obtains a canonical comparison map
`β_{X,S} : S ⊗ F(X) ⟶ F(S ⊗ X)` via a hom-set chain that invokes an enriched action of `F`.
As recorded in [Hub #2938](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938),
only the opposite mate `F(S ⊗ X) ⟶ S ⊗ F(X)` (`EnrichedTensors.tensorMate`, `enrichedTensorMate`)
is canonically induced by an enriched right adjoint `G`, and the proof on printed p. 856 (PDF p. 874)
uses that reversed direction.

This module formally refutes the literal printed direction and construction in two settings, while
leaving all mounted corrected-variance theorems in `EnrichedQuillenEquivalence.lean`,
`SimplicialTensorMate.lean`, `EnrichedQuillenAdjunctions.lean`, `EnrichedQuillenEquivalences.lean`,
and `DerivedEnrichedQuillenEquivalences.lean` untouched.

## 1. Poset-enriched model category counterexample (HTT §A.3.1 p. 854 & Proposition A.3.1.10)

Adapted from the `Pos`-enriched counterexample constructed and verified by **Keima Akasaka
(`@Yonoha`)** in
[Hub #2938 (`#issuecomment-7944311414`)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938#issuecomment-7944311414),
upgraded here to full `IsMonoidalModelCategory` and `IsEnrichedModelCategory` instances with the
trivial model structure (`W = Iso`, `Cof = All`, `Fib = All`):

* `PosEnrichedCounterexample.PosBase`: partial orders (`PartOrd.{u}`) with Cartesian product,
  internal hom `OrderHom`, and trivial model structure (`PosBase.posBase_isMonoidalModelCategory`).
* `PosEnrichedCounterexample.PosPointwise` (`C`) and `PosEnrichedCounterexample.PosDiscrete` (`D`):
  both have underlying category `PosBase.{u}` with the trivial model structure, enriched over
  `PosBase.{u}` by pointwise-ordered `OrderHom` on `C` and locally discrete `OrderHom` on `D`,
  with explicit enriched tensors and cotensors (`PosPointwise.isEnrichedModelCategory`,
  `PosDiscrete.isEnrichedModelCategory`).
* `posRightFunctor : EnrichedFunctor PosBase D C` and `posLeftFunctor : C ⥤ D` are both the
  identity on underlying categories, forming a Quillen equivalence (`posQuillenEquivalence`) with
  every object of `C` cofibrant (`posAllCofibrant`).
* **Refutations**:
  - `not_exists_enrichedFunctor_posLeft`: `F` admits no `PosBase`-enriched functor structure
    (the distinct constant `0` and `1` maps `1 ⟶ [1]` are ordered in `C` but incomparable in `D`).
  - `posTensorMate_not_injective`: the actual corrected mate `F([1] ⊗ 1) ⟶ [1] ⊗ F(1)` is
    non-injective (hence not a weak equivalence; correspondingly `not_posRight_enrichedWeakEquivalence`
    shows `G` fails to be an enriched weak equivalence).
  - `not_exists_posReverseMate_commuting_endpoints` and `isEmpty_posReverseMateNatTrans`: no map
    `[1] ⊗_D F(1) ⟶ F([1] ⊗_C 1)` commutes with both endpoint inclusions `0, 1 : 1 ⟶ [1]`, so no
    natural reverse mate `S ⊗_D F(1) ⟶ F(S ⊗_C 1)` exists at all.

## 2. Simplicial model category counterexample (HTT Remark A.3.1.9 & Proposition A.3.1.10)

Built directly on Mathlib's `SSet.sdExAdjunction : SSet.sd ⊣ SSet.ex` and
`lean-formalizations`'s `sdLastVertex` / `SubdivisionAnodyne` / `ExInfinityWeakEquivalence`:

* Over `S = SSet.{u}` with the Kan–Quillen model structure (`IsSimplicialModelCategory.{u} SSet.{u}`),
  `exEnriched : EnrichedFunctor SSet SSet SSet` enriches `SSet.ex` using `sdLastVertex`, giving a
  Quillen equivalence `sdExQuillenAdjunction` (`sdExQuillenEquivalence`) of simplicial model
  categories where every object is cofibrant.
* **Positive witness**: the actual corrected mate `sd (X ⊗ K) ⟶ sd X ⊗ K` is a Kan–Quillen weak
  equivalence (`sdEx_tensorMate_weakEquivalence`), and the restriction of `exEnriched` to Kan
  complexes is a simplicial weak equivalence (`sdEx_bifibrantRestriction_isEnrichedWeakEquivalence`).
* **Refutations**:
  - `not_exists_enrichedFunctor_sd`: `SSet.sd` admits no simplicial enrichment (a simplicial action
    on `ihom Δ[0] Δ[1] ≅ Δ[1]` would force a `1`-simplex in `sd Δ[1]` from `{0}` to `{1}`,
    contradicting `{0} ⊈ {1}`).
  - `not_exists_sdReverseMate_commuting_endpoints` and `isEmpty_sdReverseMateNatTrans`: no morphism
    `sd Δ[0] ⊗ Δ[1] ⟶ sd (Δ[0] ⊗ Δ[1])` commutes with both endpoint inclusions `δ 1, δ 0 : Δ[0] ⟶ Δ[1]`,
    so no natural reverse mate `K ⊗ sd Δ[0] ⟶ sd (K ⊗ Δ[0])` exists even for simplicial model
    categories.

## Main statements

* `PrintedEnrichedLeftAdjointEnrichmentStatement` and `not_printedEnrichedLeftAdjointEnrichmentStatement`:
  refutation of the printed p. 854 assumption that `F` acts on enriched mapping objects.
* `PrintedEnrichedReverseTensorMateStatement` and `not_printedEnrichedReverseTensorMateStatement`:
  refutation of the literal printed tensor-mate direction `S ⊗ F(X) ⟶ F(S ⊗ X)` of HTT pp. 854–855
  and Proposition A.3.1.10 (via `@Yonoha`'s `Pos`-enriched model category fixture).
* `PrintedSimplicialLeftAdjointEnrichmentStatement`, `not_printedSimplicialLeftAdjointEnrichmentStatement`,
  `PrintedSimplicialReverseTensorMateStatement`, and `not_printedSimplicialReverseTensorMateStatement`:
  refutation of the literal printed tensor-mate direction of HTT Remark A.3.1.9 (and Proposition
  A.3.1.10 in the simplicial setting) via `SSet.sd ⊣ SSet.ex`.

Note on tensor argument order: in the Book's `EnrichedTensors`, `T.tensor X S` (`(T.tensorParameter X).obj S`)
denotes the tensor of `X` by `S`. Both counterexamples live over symmetric Cartesian monoidal model
categories (`Pos` and `SSet`), so `S ⊗ X` and `X ⊗ S` are canonically isomorphic.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed HomotopicalAlgebra MorphismProperty Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ## Part 1: `@Yonoha`'s `Pos`-enriched model category counterexample (Hub #2938) -/

namespace PosEnrichedCounterexample

/-- Partial orders in universe `u`, as a dedicated wrapper equivalent to `PartOrd.{u}` to avoid
global typeclass instances on `PartOrd`. -/
structure PosBase where
  /-- The underlying type. -/
  carrier : Type u
  /-- Its partial order structure. -/
  [str : PartialOrder carrier]

attribute [instance] PosBase.str

namespace PosBase

/-- Construct an object of `PosBase.{u}` from a partially ordered type. -/
abbrev of (α : Type u) [PartialOrder α] : PosBase.{u} := ⟨α⟩

instance : CoeSort PosBase.{u} (Type u) := ⟨PosBase.carrier⟩

/-- Morphisms in `PosBase.{u}` are monotone maps. -/
@[ext]
structure Hom (X Y : PosBase.{u}) where
  /-- The underlying order-preserving map. -/
  hom : X.carrier →o Y.carrier

instance : Category.{u} PosBase.{u} where
  Hom X Y := Hom X Y
  id _ := ⟨OrderHom.id⟩
  comp f g := ⟨g.hom.comp f.hom⟩

@[ext]
theorem hom_ext {X Y : PosBase.{u}} {f g : X ⟶ Y} (h : ∀ x : X.carrier, f.hom x = g.hom x) :
    f = g :=
  Hom.ext (OrderHom.ext _ _ (funext h))

@[simp] theorem hom_id (X : PosBase.{u}) : (𝟙 X : X ⟶ X).hom = OrderHom.id := rfl
@[simp] theorem hom_comp {X Y Z : PosBase.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Equivalence `PosBase.{u} ≌ PartOrd.{u}`. -/
def equivPartOrd : PosBase.{u} ≌ PartOrd.{u} where
  functor := { obj X := PartOrd.of X.carrier, map f := PartOrd.ofHom f.hom }
  inverse := { obj X := PosBase.of X, map f := ⟨f.hom⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Construct an isomorphism in `PosBase.{u}` from two mutually inverse monotone maps. -/
def isoMk {X Y : PosBase.{u}} (f : X.carrier →o Y.carrier) (g : Y.carrier →o X.carrier)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) : X ≅ Y where
  hom := ⟨f⟩
  inv := ⟨g⟩
  hom_inv_id := by ext x; exact hfg x
  inv_hom_id := by ext y; exact hgf y

/-! ### Limits and colimits in `PosBase` -/

/-- Carrier of explicit limits in `PosBase`. -/
def limitCarrier {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) : Type u :=
  { s : ∀ j : J, (F.obj j).carrier // ∀ {i j : J} (f : i ⟶ j), (F.map f).hom (s i) = s j }

instance {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) :
    PartialOrder (limitCarrier F) :=
  inferInstanceAs (PartialOrder (Subtype _))

/-- Explicit limit cone in `PosBase`. -/
def limitCone {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) : Cone F where
  pt := PosBase.of (limitCarrier F)
  π :=
    { app j := ⟨⟨fun s ↦ s.1 j, fun _ _ h ↦ h j⟩⟩
      naturality _ _ f := by
        ext s
        exact (s.2 f).symm }

/-- Universal property of `limitCone` in `PosBase`. -/
def isLimitCone {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) :
    IsLimit (limitCone F) where
  lift s := ⟨⟨fun x ↦ ⟨fun j ↦ (s.π.app j).hom x, fun f ↦
      congrArg (fun g : s.pt ⟶ F.obj _ ↦ g.hom x) (s.w f)⟩,
    fun _ _ h j ↦ (s.π.app j).hom.monotone h⟩⟩
  fac _ _ := rfl
  uniq s m hm := by
    ext x
    apply Subtype.ext
    funext j
    exact congrArg (fun g : s.pt ⟶ F.obj j ↦ g.hom x) (hm j)

instance : HasLimitsOfSize.{u, u} PosBase.{u} where
  has_limits_of_shape _ _ := ⟨fun F ↦ ⟨⟨limitCone F, isLimitCone F⟩⟩⟩

instance : HasFiniteLimits PosBase.{u} := hasFiniteLimits_of_hasLimitsOfSize PosBase.{u}

/-- Pre-quotient carrier for explicit colimits in `PosBase`. -/
structure ColimitPre {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) where
  /-- Diagram index. -/
  j : J
  /-- Element in `F.obj j`. -/
  val : (F.obj j).carrier

/-- Generating relation for the preorder on `ColimitPre F`. -/
def colimitStep {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u})
    (a b : ColimitPre F) : Prop :=
  (∃ (h : a.j = b.j), h ▸ a.val ≤ b.val) ∨
  (∃ f : a.j ⟶ b.j, (F.map f).hom a.val = b.val) ∨
  (∃ f : b.j ⟶ a.j, (F.map f).hom b.val = a.val)

instance {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) :
    Preorder (ColimitPre F) where
  le a b := Relation.ReflTransGen (colimitStep F) a b
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- Carrier of explicit colimits in `PosBase`. -/
def colimitCarrier {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) : Type u :=
  Antisymmetrization (ColimitPre F) (· ≤ ·)

instance {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) :
    PartialOrder (colimitCarrier F) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (ColimitPre F) (· ≤ ·)))

/-- Explicit colimit cocone in `PosBase`. -/
def colimitCocone {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) : Cocone F where
  pt := PosBase.of (colimitCarrier F)
  ι :=
    { app j := ⟨⟨fun x ↦ toAntisymmetrization (· ≤ ·) (⟨j, x⟩ : ColimitPre F),
        fun _ _ h ↦ (toAntisymmetrization_le_toAntisymmetrization_iff).2
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, h⟩))⟩⟩
      naturality i j f := by
        ext x
        exact Quotient.sound
          ⟨Relation.ReflTransGen.single (Or.inr (Or.inr ⟨f, rfl⟩)),
           Relation.ReflTransGen.single (Or.inr (Or.inl ⟨f, rfl⟩))⟩ }

/-- Universal property of `colimitCocone` in `PosBase`. -/
def isColimitCocone {J : Type u} [Category.{u} J] (F : J ⥤ PosBase.{u}) :
    IsColimit (colimitCocone F) where
  desc s :=
    let g : ColimitPre F →o s.pt.carrier :=
      { toFun := fun p ↦ (s.ι.app p.j).hom p.val
        monotone' := by
          intro a b h
          induction h with
          | refl => exact le_rfl
          | tail _ hstep ih =>
            refine ih.trans ?_
            rename_i b' c' _
            cases b' with | mk j₁ x₁ =>
            cases c' with | mk j₂ x₂ =>
            dsimp only at *
            rcases hstep with ⟨heq, hxy⟩ | ⟨f, hf⟩ | ⟨f, hf⟩
            · cases heq
              exact (s.ι.app _).hom.monotone hxy
            · dsimp only at f hf
              rw [← hf]
              exact le_of_eq (congrArg (fun k : F.obj j₁ ⟶ s.pt ↦ k.hom x₁) (s.w f)).symm
            · dsimp only at f hf
              rw [← hf]
              exact le_of_eq (congrArg (fun k : F.obj j₂ ⟶ s.pt ↦ k.hom x₂) (s.w f)) }
    ⟨⟨Quotient.lift g (fun _ _ h ↦ le_antisymm (g.monotone h.1) (g.monotone h.2)),
      fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ g.monotone h⟩⟩
  fac _ _ := rfl
  uniq s m hm := by
    ext z
    obtain ⟨p, rfl⟩ := Quotient.exists_rep z
    exact congrArg (fun k : F.obj p.j ⟶ s.pt ↦ k.hom p.val) (hm p.j)

instance : HasColimitsOfSize.{u, u} PosBase.{u} where
  has_colimits_of_shape _ _ := ⟨fun F ↦ ⟨⟨colimitCocone F, isColimitCocone F⟩⟩⟩

instance : HasFiniteColimits PosBase.{u} := hasFiniteColimits_of_hasColimitsOfSize PosBase.{u}

/-! ### Closed Cartesian monoidal structure on `PosBase` -/

/-- Product of two partial orders. -/
abbrev prodObj (X Y : PosBase.{u}) : PosBase.{u} := PosBase.of (X.carrier × Y.carrier)

/-- Terminal one-element partial order. -/
abbrev unitObj : PosBase.{u} := PosBase.of PUnit.{u + 1}

/-- Internal hom of partial orders: monotone maps with pointwise order. -/
abbrev ihomObj (X Y : PosBase.{u}) : PosBase.{u} := PosBase.of (X.carrier →o Y.carrier)

instance : MonoidalCategoryStruct PosBase.{u} where
  tensorObj := prodObj
  whiskerLeft _ _ _ g := ⟨⟨fun p ↦ (p.1, g.hom p.2), fun _ _ h ↦ ⟨h.1, g.hom.monotone h.2⟩⟩⟩
  whiskerRight f _ := ⟨⟨fun p ↦ (f.hom p.1, p.2), fun _ _ h ↦ ⟨f.hom.monotone h.1, h.2⟩⟩⟩
  tensorHom f g := ⟨⟨fun p ↦ (f.hom p.1, g.hom p.2),
    fun _ _ h ↦ ⟨f.hom.monotone h.1, g.hom.monotone h.2⟩⟩⟩
  tensorUnit := unitObj
  associator _ _ _ := isoMk
    ⟨fun p ↦ (p.1.1, (p.1.2, p.2)), fun _ _ h ↦ ⟨h.1.1, ⟨h.1.2, h.2⟩⟩⟩
    ⟨fun p ↦ ((p.1, p.2.1), p.2.2), fun _ _ h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  leftUnitor _ := isoMk
    ⟨fun p ↦ p.2, fun _ _ h ↦ h.2⟩
    ⟨fun x ↦ (PUnit.unit, x), fun _ _ h ↦ ⟨le_rfl, h⟩⟩
    (fun ⟨⟨⟩, _⟩ ↦ rfl) (fun _ ↦ rfl)
  rightUnitor _ := isoMk
    ⟨fun p ↦ p.1, fun _ _ h ↦ h.1⟩
    ⟨fun x ↦ (x, PUnit.unit), fun _ _ h ↦ ⟨h, le_rfl⟩⟩
    (fun ⟨_, ⟨⟩⟩ ↦ rfl) (fun _ ↦ rfl)

instance : MonoidalCategory PosBase.{u} where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : BraidedCategory PosBase.{u} where
  braiding _ _ := isoMk
    ⟨fun p ↦ (p.2, p.1), fun _ _ h ↦ ⟨h.2, h.1⟩⟩
    ⟨fun p ↦ (p.2, p.1), fun _ _ h ↦ ⟨h.2, h.1⟩⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  braiding_naturality_left := by intros; rfl
  braiding_naturality_right := by intros; rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

instance : SymmetricCategory PosBase.{u} where
  symmetry _ _ := rfl

/-- The internal-hom functor `PosBase ⥤ PosBase` for a fixed `X`. -/
def ihomFunctor (X : PosBase.{u}) : PosBase.{u} ⥤ PosBase.{u} where
  obj Y := ihomObj X Y
  map g := ⟨⟨fun f ↦ g.hom.comp f, fun _ _ h x ↦ g.hom.monotone (h x)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Currying adjunction `tensorLeft X ⊣ ihomFunctor X` via stock `OrderHom.curry`. -/
def tensorLeftAdjunction (X : PosBase.{u}) : tensorLeft X ⊣ ihomFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv Y Z :=
        { toFun f := ⟨OrderHom.curry ⟨fun p : Y.carrier × X.carrier ↦ f.hom (p.2, p.1),
            fun _ _ h ↦ f.hom.monotone ⟨h.2, h.1⟩⟩⟩
          invFun g :=
            let m : Y.carrier →o (X.carrier →o Z.carrier) := g.hom
            ⟨⟨fun p : X.carrier × Y.carrier ↦ m p.2 p.1,
              fun a b h ↦ (m.monotone h.2 a.1).trans ((m b.2).monotone h.1)⟩⟩
          left_inv f := by ext ⟨x, y⟩; rfl
          right_inv g := by
            apply hom_ext
            intro y
            apply OrderHom.ext
            funext x
            rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

instance : MonoidalClosed PosBase.{u} where
  closed X := ⟨ihomFunctor X, tensorLeftAdjunction X⟩

/-- The trivial model structure on `PosBase.{u}` (`W = Iso`, `Cof = All`, `Fib = All`). -/
instance : ModelCategory PosBase.{u} := trivialModelStructure PosBase.{u}

/-- `PosBase.{u}` with the Cartesian product and trivial model structure is a monoidal model
category (HTT Definition A.3.1.2). -/
instance posBase_isMonoidalModelCategory : IsMonoidalModelCategory PosBase.{u} where
  tensor := by
    refine ⟨fun X ↦ (tensorLeftAdjunction X).leftAdjoint_preservesColimits,
      fun X ↦ ((tensorLeftAdjunction X).ofNatIsoLeft
        (BraidedCategory.tensorLeftIsoTensorRight X)).leftAdjoint_preservesColimits,
      fun X Y K L i j Q _ _ ↦ ⟨trivialModelStructure_cofibration PosBase.{u} _, fun hw ↦ ?_⟩⟩
    rw [mem_trivialCofibrations_iff]
    refine ⟨trivialModelStructure_cofibration PosBase.{u} _,
      (trivialModelStructure_weakEquivalence_iff PosBase.{u} _).2 ?_⟩
    rcases hw with hi | hj
    · have : IsIso i := (trivialModelStructure_weakEquivalence_iff PosBase.{u} i).1 hi
      have := Q.isPushout.isIso_inr_of_isIso
      have : IsIso (Q.inr ≫ Q.ι) := by rw [Q.inr_ι]; infer_instance
      exact IsIso.of_isIso_comp_left Q.inr Q.ι
    · have : IsIso j := (trivialModelStructure_weakEquivalence_iff PosBase.{u} j).1 hj
      have := Q.isPushout.isIso_inl_of_isIso
      have : IsIso (Q.inl ≫ Q.ι) := by rw [Q.inl_ι]; infer_instance
      exact IsIso.of_isIso_comp_left Q.inl Q.ι
  isCofibrant_unit := trivialModelStructure_cofibration PosBase.{u} _
  tensorLeft_isLeftAdjoint a := (tensorLeftAdjunction a).isLeftAdjoint
  tensorRight_isLeftAdjoint a :=
    ((tensorLeftAdjunction a).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight a)).isLeftAdjoint

end PosBase

/-! ### Helper: trivial-model enriched pushout-product -/

private theorem trivialModel_isEnrichedModelCategory
    {A : Type (u + 1)} [Category.{u} A] [HasFiniteLimits A] [HasFiniteColimits A]
    [EnrichedOrdinaryCategory PosBase.{u} A]
    (T : EnrichedTensors PosBase.{u} A) (R : EnrichedCotensors PosBase.{u} A) :
    letI := trivialModelStructure A
    IsEnrichedModelCategory PosBase.{u} A := by
  let _ := trivialModelStructure A
  refine isEnrichedModelCategory_iff_exists.2 ⟨⟨R⟩, T, ?_⟩
  intro X Y K L i j Q _ _
  refine ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration A _), fun hw ↦ ?_⟩
  rw [← weakEquivalence_iff, trivialModelStructure_weakEquivalence_iff]
  rcases hw with hi | hj
  · have : IsIso i := (trivialModelStructure_weakEquivalence_iff A i).1
      ((weakEquivalence_iff i).2 hi)
    have := Q.isPushout.isIso_inr_of_isIso
    have : IsIso (Q.inr ≫ Q.ι) := by rw [Q.inr_ι]; infer_instance
    exact IsIso.of_isIso_comp_left Q.inr Q.ι
  · have : IsIso j := (trivialModelStructure_weakEquivalence_iff PosBase.{u} j).1
      ((weakEquivalence_iff j).2 hj)
    have := Q.isPushout.isIso_inl_of_isIso
    have : IsIso (Q.inl ≫ Q.ι) := by rw [Q.inl_ι]; infer_instance
    exact IsIso.of_isIso_comp_left Q.inl Q.ι

/-! ### `PosPointwise` (`C`): `Pos` with pointwise-ordered enriched Hom -/

/-- The category `C = Pos` enriched over `PosBase` by pointwise-ordered `OrderHom`
(from `@Yonoha`, Hub `#2938#issuecomment-7944311414`). -/
structure PosPointwise where
  /-- The underlying object of `PosBase`. -/
  toPos : PosBase.{u}

namespace PosPointwise

instance : Category.{u} PosPointwise.{u} where
  Hom X Y := X.toPos ⟶ Y.toPos
  id X := 𝟙 X.toPos
  comp f g := f ≫ g

/-- Equivalence `PosPointwise ≌ PosBase`. -/
def equivPosBase : PosPointwise.{u} ≌ PosBase.{u} where
  functor := { obj := PosPointwise.toPos, map := id }
  inverse := { obj := PosPointwise.mk, map := id }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance : HasLimitsOfSize.{u, u} PosPointwise.{u} where
  has_limits_of_shape _ _ := ⟨fun F ↦
    let c := PosBase.limitCone (F ⋙ equivPosBase.functor)
    let hc := PosBase.isLimitCone (F ⋙ equivPosBase.functor)
    ⟨⟨{ pt := ⟨c.pt⟩
        π := { app j := c.π.app j, naturality _ _ f := c.π.naturality f } },
      { lift s := hc.lift
          { pt := s.pt.toPos
            π := { app j := s.π.app j, naturality _ _ f := s.π.naturality f } }
        fac _ j := hc.fac _ j
        uniq s m hm := hc.uniq
          { pt := s.pt.toPos
            π := { app j := s.π.app j, naturality _ _ f := s.π.naturality f } } m hm }⟩⟩⟩

instance : HasColimitsOfSize.{u, u} PosPointwise.{u} where
  has_colimits_of_shape _ _ := ⟨fun F ↦
    let c := PosBase.colimitCocone (F ⋙ equivPosBase.functor)
    let hc := PosBase.isColimitCocone (F ⋙ equivPosBase.functor)
    ⟨⟨{ pt := ⟨c.pt⟩
        ι := { app j := c.ι.app j, naturality _ _ f := c.ι.naturality f } },
      { desc s := hc.desc
          { pt := s.pt.toPos
            ι := { app j := s.ι.app j, naturality _ _ f := s.ι.naturality f } }
        fac _ j := hc.fac _ j
        uniq s m hm := hc.uniq
          { pt := s.pt.toPos
            ι := { app j := s.ι.app j, naturality _ _ f := s.ι.naturality f } } m hm }⟩⟩⟩

instance : HasFiniteLimits PosPointwise.{u} := hasFiniteLimits_of_hasLimitsOfSize PosPointwise.{u}

instance : HasFiniteColimits PosPointwise.{u} :=
  hasFiniteColimits_of_hasColimitsOfSize PosPointwise.{u}

instance : ModelCategory PosPointwise.{u} := trivialModelStructure PosPointwise.{u}

instance : EnrichedCategory PosBase.{u} PosPointwise.{u} where
  Hom X Y := PosBase.ihomObj X.toPos Y.toPos
  id _ := PosBase.Hom.mk ⟨fun (_ : PUnit) ↦ OrderHom.id, fun _ _ _ _ ↦ le_rfl⟩
  comp X Y Z := PosBase.Hom.mk
    ⟨fun (fg : (X.toPos.carrier →o Y.toPos.carrier) × (Y.toPos.carrier →o Z.toPos.carrier)) ↦
      fg.2.comp fg.1,
     fun a b (h : a.1 ≤ b.1 ∧ a.2 ≤ b.2) x ↦ (h.2 (a.1 x)).trans (b.2.monotone (h.1 x))⟩
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

instance : EnrichedOrdinaryCategory PosBase.{u} PosPointwise.{u} where
  homEquiv {X Y} :=
    { toFun f := PosBase.Hom.mk ⟨fun (_ : PUnit) ↦ f.hom, fun _ _ _ _ ↦ le_rfl⟩
      invFun g := PosBase.Hom.mk (g.hom (PUnit.unit : PUnit))
      left_inv _ := rfl
      right_inv g := by
        apply PosBase.hom_ext
        intro ⟨⟩
        rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-- Enriched tensors in `PosPointwise`: `X ⊗ K = X × K` via `OrderHom.curry`. -/
def tensors : EnrichedTensors PosBase.{u} PosPointwise.{u} where
  tensor X K := ⟨PosBase.prodObj X.toPos K⟩
  unit X K := PosBase.Hom.mk
    ⟨fun (k : K.carrier) ↦ (⟨fun (x : X.toPos.carrier) ↦ (x, k), fun _ _ h ↦ ⟨h, le_rfl⟩⟩ :
      X.toPos.carrier →o (X.toPos.carrier × K.carrier)),
     fun _ _ h _ ↦ ⟨le_rfl, h⟩⟩
  represents X Y K L := by
    let e : (L ⟶ PosBase.ihomObj (PosBase.prodObj X.toPos K) Y.toPos) ≃
        (PosBase.prodObj K L ⟶ PosBase.ihomObj X.toPos Y.toPos) :=
      { toFun f := PosBase.Hom.mk
          ⟨fun (kl : K.carrier × L.carrier) ↦ ⟨fun x ↦ (f.hom kl.2) (x, kl.1),
            fun _ _ h ↦ (f.hom kl.2).monotone ⟨h, le_rfl⟩⟩,
           fun a b h x ↦ (f.hom.monotone h.2 (x, a.1)).trans
             ((f.hom b.2).monotone ⟨le_rfl, h.1⟩)⟩
        invFun g := PosBase.Hom.mk
          ⟨fun (l : L.carrier) ↦ ⟨fun xk ↦ (g.hom (xk.2, l)) xk.1,
            fun a b h ↦ (g.hom.monotone (show (a.2, l) ≤ (b.2, l) from ⟨h.2, le_rfl⟩) a.1).trans
              ((g.hom (b.2, l)).monotone h.1)⟩,
           fun l₁ l₂ h xk ↦ g.hom.monotone (show (xk.2, l₁) ≤ (xk.2, l₂) from ⟨le_rfl, h⟩) xk.1⟩
        left_inv f := by
          apply PosBase.hom_ext
          intro l
          apply OrderHom.ext
          funext ⟨x, k⟩
          rfl
        right_inv g := by
          apply PosBase.hom_ext
          intro ⟨k, l⟩
          apply OrderHom.ext
          funext x
          rfl }
    exact e.bijective

/-- Enriched cotensors in `PosPointwise`: `Y ^ K = (K →o Y)`. -/
def cotensors : EnrichedCotensors PosBase.{u} PosPointwise.{u} where
  cotensor Y K := ⟨PosBase.ihomObj K Y.toPos⟩
  counit Y K := PosBase.Hom.mk
    ⟨fun (k : K.carrier) ↦ (⟨fun (f : K.carrier →o Y.toPos.carrier) ↦ f k,
      fun _ _ h ↦ h k⟩ : (K.carrier →o Y.toPos.carrier) →o Y.toPos.carrier),
     fun _ _ h f ↦ f.monotone h⟩
  represents Y X K L := by
    let e : (L ⟶ PosBase.ihomObj X.toPos (PosBase.ihomObj K Y.toPos)) ≃
        (PosBase.prodObj L K ⟶ PosBase.ihomObj X.toPos Y.toPos) :=
      { toFun f := PosBase.Hom.mk
          ⟨fun (lk : L.carrier × K.carrier) ↦ ⟨fun x ↦ (f.hom lk.1) x lk.2,
            fun _ _ h ↦ (f.hom lk.1).monotone h lk.2⟩,
           fun a b h x ↦ (f.hom.monotone h.1 x a.2).trans (((f.hom b.1) x).monotone h.2)⟩
        invFun g := PosBase.Hom.mk
          ⟨fun (l : L.carrier) ↦ ⟨fun x ↦ ⟨fun k ↦ (g.hom (l, k)) x,
            fun k₁ k₂ h ↦ g.hom.monotone (show (l, k₁) ≤ (l, k₂) from ⟨le_rfl, h⟩) x⟩,
            fun _ _ h k ↦ (g.hom (l, k)).monotone h⟩,
           fun l₁ l₂ h x k ↦ g.hom.monotone (show (l₁, k) ≤ (l₂, k) from ⟨h, le_rfl⟩) x⟩
        left_inv f := by
          apply PosBase.hom_ext
          intro l
          apply OrderHom.ext
          funext x
          apply OrderHom.ext
          funext k
          rfl
        right_inv g := by
          apply PosBase.hom_ext
          intro ⟨l, k⟩
          apply OrderHom.ext
          funext x
          rfl }
    exact e.bijective

/-- `PosPointwise` is a `PosBase`-enriched model category (HTT Definition A.3.1.5). -/
theorem isEnrichedModelCategory : IsEnrichedModelCategory PosBase.{u} PosPointwise.{u} :=
  trivialModel_isEnrichedModelCategory tensors cotensors

end PosPointwise

/-! ### `PosDiscrete` (`D`): `Pos` with locally discrete enriched Hom -/

/-- A type endowed with the discrete partial order (`a ≤ b ↔ a = b`). -/
@[ext]
structure DiscPos (α : Type u) where
  /-- The underlying element. -/
  val : α

instance (α : Type u) : PartialOrder (DiscPos α) where
  le a b := a.val = b.val
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := DiscPos.ext h

/-- Connected components of a poset, as the quotient by the order relation `≤`. -/
def PosComp (K : PosBase.{u}) : Type u :=
  Quot (fun a b : K.carrier ↦ a ≤ b)

/-- The canonical projection from a poset to its connected components. -/
def PosComp.mk {K : PosBase.{u}} (k : K.carrier) : PosComp K :=
  Quot.mk (fun a b : K.carrier ↦ a ≤ b) k

theorem PosComp.sound {K : PosBase.{u}} {a b : K.carrier} (h : a ≤ b) :
    PosComp.mk a = PosComp.mk b :=
  Quot.sound h

/-- Monotone maps from `K` into a discrete partial order correspond to functions on `PosComp K`. -/
def posCompHomEquiv (K : PosBase.{u}) (α : Type u) :
    (K.carrier →o DiscPos α) ≃ (PosComp K → α) where
  toFun f := Quot.lift (fun k ↦ (f k).val) (fun _ _ h ↦ f.monotone h)
  invFun g := ⟨fun k ↦ ⟨g (PosComp.mk k)⟩, fun _ _ h ↦ congrArg g (PosComp.sound h)⟩
  left_inv f := by ext k; rfl
  right_inv g := by funext c; refine Quot.inductionOn c fun k ↦ rfl

/-- The category `D = Pos` enriched over `PosBase` by locally discrete `OrderHom`
(from `@Yonoha`, Hub `#2938#issuecomment-7944311414`). -/
structure PosDiscrete where
  /-- The underlying object of `PosBase`. -/
  toPos : PosBase.{u}

namespace PosDiscrete

instance : Category.{u} PosDiscrete.{u} where
  Hom X Y := X.toPos ⟶ Y.toPos
  id X := 𝟙 X.toPos
  comp f g := f ≫ g

/-- Equivalence `PosDiscrete ≌ PosBase`. -/
def equivPosBase : PosDiscrete.{u} ≌ PosBase.{u} where
  functor := { obj := PosDiscrete.toPos, map := id }
  inverse := { obj := PosDiscrete.mk, map := id }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance : HasLimitsOfSize.{u, u} PosDiscrete.{u} where
  has_limits_of_shape _ _ := ⟨fun F ↦
    let c := PosBase.limitCone (F ⋙ equivPosBase.functor)
    let hc := PosBase.isLimitCone (F ⋙ equivPosBase.functor)
    ⟨⟨{ pt := ⟨c.pt⟩
        π := { app j := c.π.app j, naturality _ _ f := c.π.naturality f } },
      { lift s := hc.lift
          { pt := s.pt.toPos
            π := { app j := s.π.app j, naturality _ _ f := s.π.naturality f } }
        fac _ j := hc.fac _ j
        uniq s m hm := hc.uniq
          { pt := s.pt.toPos
            π := { app j := s.π.app j, naturality _ _ f := s.π.naturality f } } m hm }⟩⟩⟩

instance : HasColimitsOfSize.{u, u} PosDiscrete.{u} where
  has_colimits_of_shape _ _ := ⟨fun F ↦
    let c := PosBase.colimitCocone (F ⋙ equivPosBase.functor)
    let hc := PosBase.isColimitCocone (F ⋙ equivPosBase.functor)
    ⟨⟨{ pt := ⟨c.pt⟩
        ι := { app j := c.ι.app j, naturality _ _ f := c.ι.naturality f } },
      { desc s := hc.desc
          { pt := s.pt.toPos
            ι := { app j := s.ι.app j, naturality _ _ f := s.ι.naturality f } }
        fac _ j := hc.fac _ j
        uniq s m hm := hc.uniq
          { pt := s.pt.toPos
            ι := { app j := s.ι.app j, naturality _ _ f := s.ι.naturality f } } m hm }⟩⟩⟩

instance : HasFiniteLimits PosDiscrete.{u} := hasFiniteLimits_of_hasLimitsOfSize PosDiscrete.{u}

instance : HasFiniteColimits PosDiscrete.{u} :=
  hasFiniteColimits_of_hasColimitsOfSize PosDiscrete.{u}

instance : ModelCategory PosDiscrete.{u} := trivialModelStructure PosDiscrete.{u}

instance : EnrichedCategory PosBase.{u} PosDiscrete.{u} where
  Hom X Y := PosBase.of (DiscPos (X.toPos.carrier →o Y.toPos.carrier))
  id _ := PosBase.Hom.mk ⟨fun (_ : PUnit) ↦ ⟨OrderHom.id⟩, fun _ _ _ ↦ rfl⟩
  comp X Y Z := PosBase.Hom.mk
    ⟨fun (fg : DiscPos (X.toPos.carrier →o Y.toPos.carrier) ×
        DiscPos (Y.toPos.carrier →o Z.toPos.carrier)) ↦
      ⟨fg.2.val.comp fg.1.val⟩,
     fun a b (h : a.1.val = b.1.val ∧ a.2.val = b.2.val) ↦ by
       change a.2.val.comp a.1.val = b.2.val.comp b.1.val
       rw [h.1, h.2]⟩
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

instance : EnrichedOrdinaryCategory PosBase.{u} PosDiscrete.{u} where
  homEquiv {X Y} :=
    { toFun f := PosBase.Hom.mk ⟨fun (_ : PUnit) ↦ ⟨f.hom⟩, fun _ _ _ ↦ rfl⟩
      invFun g := PosBase.Hom.mk (g.hom (PUnit.unit : PUnit) :
        DiscPos (X.toPos.carrier →o Y.toPos.carrier)).val
      left_inv _ := rfl
      right_inv g := by
        apply PosBase.hom_ext
        intro ⟨⟩
        rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-- Enriched tensors in `PosDiscrete`: the copower `PosComp K · X`, i.e. `DiscPos (PosComp K) × X`.
For any connected (in particular bottomed) parameter `K`, this is canonically isomorphic to `X`. -/
def tensors : EnrichedTensors PosBase.{u} PosDiscrete.{u} where
  tensor X K := ⟨PosBase.of (DiscPos (PosComp K) × X.toPos.carrier)⟩
  unit X K := PosBase.Hom.mk
    ⟨fun (k : K.carrier) ↦ (⟨⟨fun x ↦ (⟨PosComp.mk k⟩, x), fun _ _ h ↦ ⟨rfl, h⟩⟩⟩ :
      DiscPos (X.toPos.carrier →o (DiscPos (PosComp K) × X.toPos.carrier))),
     fun _ _ h ↦ by
       show (⟨fun x ↦ (⟨PosComp.mk _⟩, x), fun _ _ h' ↦ ⟨rfl, h'⟩⟩ :
         X.toPos.carrier →o (DiscPos (PosComp K) × X.toPos.carrier)) = _
       apply OrderHom.ext
       funext x
       exact Prod.ext (DiscPos.ext (PosComp.sound h)) rfl⟩
  represents X Y K L := by
    let e : (L ⟶ PosBase.of (DiscPos ((DiscPos (PosComp K) × X.toPos.carrier) →o Y.toPos.carrier))) ≃
        (PosBase.prodObj K L ⟶ PosBase.of (DiscPos (X.toPos.carrier →o Y.toPos.carrier))) :=
      { toFun f := PosBase.Hom.mk
          ⟨fun (kl : K.carrier × L.carrier) ↦
            ⟨⟨fun x ↦ (f.hom kl.2).val (⟨PosComp.mk kl.1⟩, x),
              fun _ _ h ↦ (f.hom kl.2).val.monotone ⟨rfl, h⟩⟩⟩,
           fun a b h ↦ by
             have hl : (f.hom a.2).val = (f.hom b.2).val := f.hom.monotone h.2
             have hk : PosComp.mk a.1 = PosComp.mk b.1 := PosComp.sound h.1
             show (⟨fun x ↦ (f.hom a.2).val (⟨PosComp.mk a.1⟩, x), _⟩ :
               X.toPos.carrier →o Y.toPos.carrier) = _
             apply OrderHom.ext
             funext x
             dsimp
             rw [hl, hk]⟩
        invFun g := PosBase.Hom.mk
          ⟨fun (l : L.carrier) ↦
            ⟨⟨fun cx ↦ (Quot.lift (fun k ↦ (g.hom (k, l)).val)
                (fun k₁ k₂ hk ↦ g.hom.monotone (show (k₁, l) ≤ (k₂, l) from ⟨hk, le_rfl⟩))
                cx.1.val) cx.2,
              fun p q hp ↦ by
                have hc : p.1.val = q.1.val := hp.1
                dsimp only
                rw [hc]
                refine Quot.inductionOn q.1.val fun k ↦ (g.hom (k, l)).val.monotone hp.2⟩⟩,
           fun l₁ l₂ hl ↦ by
             show (⟨fun cx ↦ _, _⟩ :
               (DiscPos (PosComp K) × X.toPos.carrier) →o Y.toPos.carrier) = _
             apply OrderHom.ext
             funext ⟨⟨c⟩, x⟩
             refine Quot.inductionOn c fun k ↦ ?_
             have hkl : (g.hom (k, l₁)).val = (g.hom (k, l₂)).val :=
               g.hom.monotone (show (k, l₁) ≤ (k, l₂) from ⟨le_rfl, hl⟩)
             exact congrArg (fun m : X.toPos.carrier →o Y.toPos.carrier ↦ m x) hkl⟩
        left_inv f := by
          apply PosBase.hom_ext
          intro l
          apply DiscPos.ext
          apply OrderHom.ext
          funext ⟨⟨c⟩, x⟩
          refine Quot.inductionOn c fun k ↦ rfl
        right_inv g := by
          apply PosBase.hom_ext
          intro ⟨k, l⟩
          apply DiscPos.ext
          apply OrderHom.ext
          funext x
          rfl }
    exact e.bijective

/-- Enriched cotensors in `PosDiscrete`: the power `PosComp K → Y` with pointwise order. -/
def cotensors : EnrichedCotensors PosBase.{u} PosDiscrete.{u} where
  cotensor Y K := ⟨PosBase.of (PosComp K → Y.toPos.carrier)⟩
  counit Y K := PosBase.Hom.mk
    ⟨fun (k : K.carrier) ↦ (⟨⟨fun (f : PosComp K → Y.toPos.carrier) ↦ f (PosComp.mk k),
      fun _ _ h ↦ h _⟩⟩ : DiscPos ((PosComp K → Y.toPos.carrier) →o Y.toPos.carrier)),
     fun _ _ h ↦ by
       show (⟨fun f ↦ f (PosComp.mk _), _⟩ :
         (PosComp K → Y.toPos.carrier) →o Y.toPos.carrier) = _
       apply OrderHom.ext
       funext f
       exact congrArg f (PosComp.sound h)⟩
  represents Y X K L := by
    let e : (L ⟶ PosBase.of (DiscPos (X.toPos.carrier →o (PosComp K → Y.toPos.carrier)))) ≃
        (PosBase.prodObj L K ⟶ PosBase.of (DiscPos (X.toPos.carrier →o Y.toPos.carrier))) :=
      { toFun f := PosBase.Hom.mk
          ⟨fun (lk : L.carrier × K.carrier) ↦
            ⟨⟨fun x ↦ (f.hom lk.1).val x (PosComp.mk lk.2),
              fun _ _ h ↦ (f.hom lk.1).val.monotone h _⟩⟩,
           fun a b h ↦ by
             have hl : (f.hom a.1).val = (f.hom b.1).val := f.hom.monotone h.1
             have hk : PosComp.mk a.2 = PosComp.mk b.2 := PosComp.sound h.2
             show (⟨fun x ↦ (f.hom a.1).val x (PosComp.mk a.2), _⟩ :
               X.toPos.carrier →o Y.toPos.carrier) = _
             apply OrderHom.ext
             funext x
             dsimp
             rw [hl, hk]⟩
        invFun g := PosBase.Hom.mk
          ⟨fun (l : L.carrier) ↦
            ⟨⟨fun x c ↦ Quot.lift (fun k ↦ (g.hom (l, k)).val x)
                (fun k₁ k₂ hk ↦ congrArg (fun m : X.toPos.carrier →o Y.toPos.carrier ↦ m x)
                  (g.hom.monotone (show (l, k₁) ≤ (l, k₂) from ⟨le_rfl, hk⟩))) c,
              fun x₁ x₂ hx c ↦ Quot.inductionOn c fun k ↦ (g.hom (l, k)).val.monotone hx⟩⟩,
           fun l₁ l₂ hl ↦ by
             show (⟨fun x c ↦ _, _⟩ :
               X.toPos.carrier →o (PosComp K → Y.toPos.carrier)) = _
             apply OrderHom.ext
             funext x
             funext c
             refine Quot.inductionOn c fun k ↦ ?_
             exact congrArg (fun m : X.toPos.carrier →o Y.toPos.carrier ↦ m x)
               (g.hom.monotone (show (l₁, k) ≤ (l₂, k) from ⟨hl, le_rfl⟩))⟩
        left_inv f := by
          apply PosBase.hom_ext
          intro l
          apply DiscPos.ext
          apply OrderHom.ext
          funext x
          funext c
          refine Quot.inductionOn c fun k ↦ rfl
        right_inv g := by
          apply PosBase.hom_ext
          intro ⟨l, k⟩
          apply DiscPos.ext
          apply OrderHom.ext
          funext x
          rfl }
    exact e.bijective

/-- `PosDiscrete` is a `PosBase`-enriched model category (HTT Definition A.3.1.5). -/
theorem isEnrichedModelCategory : IsEnrichedModelCategory PosBase.{u} PosDiscrete.{u} :=
  trivialModel_isEnrichedModelCategory tensors cotensors

end PosDiscrete

/-! ### The adjunction `posLeftFunctor ⊣ posRightFunctor` and refutations -/

/-- The enriched identity functor `G : PosDiscrete ⥤ PosPointwise`, monotone because discrete
order implies pointwise order (from `@Yonoha`, Hub `#2938#issuecomment-7944311414`). -/
def posRightFunctor : EnrichedFunctor PosBase.{u} PosDiscrete.{u} PosPointwise.{u} where
  obj X := ⟨X.toPos⟩
  map X Y := PosBase.Hom.mk
    ⟨fun (f : DiscPos (X.toPos.carrier →o Y.toPos.carrier)) ↦ f.val,
     fun _ _ (h : _ = _) ↦ le_of_eq h⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The ordinary identity left adjoint `F : PosPointwise ⥤ PosDiscrete`. -/
def posLeftFunctor : PosPointwise.{u} ⥤ PosDiscrete.{u} where
  obj X := ⟨X.toPos⟩
  map f := f

/-- The ordinary adjunction `F = id ⊣ id = enrichedUnderlying G`. -/
def posAdjunction : posLeftFunctor.{u} ⊣ enrichedUnderlying posRightFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ := Equiv.refl _
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- `(posLeftFunctor, posRightFunctor)` is a Quillen adjunction for the trivial model structures. -/
theorem posQuillenAdjunction : IsQuillenAdjunction posAdjunction.{u} where
  map_cofibration := fun {_ _} _ _ ↦ (cofibration_iff _).1 (trivialModelStructure_cofibration _ _)
  map_trivialCofibration := fun {_ _} f hf ↦ by
    rw [mem_trivialCofibrations_iff] at hf ⊢
    refine ⟨trivialModelStructure_cofibration _ _,
      (trivialModelStructure_weakEquivalence_iff _ _).2 ?_⟩
    have : IsIso f := (trivialModelStructure_weakEquivalence_iff _ f).1 hf.2
    exact inferInstance

/-- `(posLeftFunctor, posRightFunctor)` is a Quillen equivalence. -/
theorem posQuillenEquivalence : posQuillenAdjunction.{u}.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  rw [trivialModelStructure_weakEquivalence_iff PosPointwise.{u},
    trivialModelStructure_weakEquivalence_iff PosDiscrete.{u}]
  constructor
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨g, hfg, hgf⟩
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨g, hfg, hgf⟩

/-- Every object of `PosPointwise` is cofibrant. -/
theorem posAllCofibrant (X : PosPointwise.{u}) : IsCofibrant X :=
  trivialModelStructure_cofibration _ _

/-- The one-element poset `1` in `PosBase.{u}`. -/
abbrev posPoint : PosBase.{u} := PosBase.unitObj.{u}

/-- The two-element chain `[1] = {0 < 1}` in `PosBase.{u}`. -/
abbrev posInterval : PosBase.{u} := PosBase.of (ULift.{u} (Fin 2))

/-- Endpoint inclusion `0 : 1 ⟶ [1]`. -/
def posEndpoint0 : posPoint.{u} ⟶ posInterval.{u} :=
  ⟨⟨fun _ ↦ ULift.up 0, fun _ _ _ ↦ le_rfl⟩⟩

/-- Endpoint inclusion `1 : 1 ⟶ [1]`. -/
def posEndpoint1 : posPoint.{u} ⟶ posInterval.{u} :=
  ⟨⟨fun _ ↦ ULift.up 1, fun _ _ _ ↦ le_rfl⟩⟩

theorem posEndpoint0_ne_posEndpoint1 : posEndpoint0.{u} ≠ posEndpoint1.{u} := by
  intro h
  have h0 : (0 : Fin 2) = 1 :=
    congrArg (fun f : posPoint.{u} ⟶ posInterval.{u} ↦ (f.hom PUnit.unit).down) h
  exact Fin.zero_ne_one h0

/-- **Refutation of the printed p. 854 enriched action of `F` (`@Yonoha`, Hub #2938).**
The ordinary left adjoint `F = posLeftFunctor` admits no `PosBase`-enriched functor structure,
because the distinct constant `0` and `1` maps `1 ⟶ [1]` satisfy `const 0 ≤ const 1` in
`PosPointwise` but are incomparable in the discrete hom of `PosDiscrete`. -/
theorem not_exists_enrichedFunctor_posLeft :
    ¬ ∃ F' : EnrichedFunctor PosBase.{u} PosPointwise.{u} PosDiscrete.{u},
      Nonempty (enrichedUnderlying F' ≅ posLeftFunctor.{u}) := by
  rintro ⟨F', ⟨e⟩⟩
  let x : PosPointwise.{u} := ⟨posPoint⟩
  let y : PosPointwise.{u} := ⟨posInterval⟩
  have hle : (posEndpoint0.{u}.hom : x.toPos.carrier →o y.toPos.carrier) ≤ posEndpoint1.{u}.hom := by
    intro _
    exact Fin.zero_le 1
  have hmap : ((F'.map x y).hom (posEndpoint0.{u}.hom : x.toPos.carrier →o y.toPos.carrier) :
      DiscPos ((F'.obj x).toPos.carrier →o (F'.obj y).toPos.carrier)).val =
      ((F'.map x y).hom (posEndpoint1.{u}.hom : x.toPos.carrier →o y.toPos.carrier) :
      DiscPos ((F'.obj x).toPos.carrier →o (F'.obj y).toPos.carrier)).val :=
    (F'.map x y).hom.monotone hle
  have hunder : (enrichedUnderlying F').map (X := x) (Y := y) posEndpoint0.{u} =
      (enrichedUnderlying F').map (X := x) (Y := y) posEndpoint1.{u} :=
    PosBase.Hom.ext hmap
  have hnat0 := e.hom.naturality (X := x) (Y := y) posEndpoint0.{u}
  have hnat1 := e.hom.naturality (X := x) (Y := y) posEndpoint1.{u}
  have hF : posLeftFunctor.{u}.map (X := x) (Y := y) posEndpoint0.{u} =
      posLeftFunctor.{u}.map (X := x) (Y := y) posEndpoint1.{u} := by
    apply (cancel_epi (e.hom.app x)).1
    rw [← hnat0, ← hnat1, hunder]
  exact posEndpoint0_ne_posEndpoint1 hF

/-- Explicit formula for the corrected mate in the `Pos`-enriched counterexample. -/
theorem posTensorMate_apply (X : PosPointwise.{u}) (K : PosBase.{u}) (x : X.toPos.carrier)
    (k : K.carrier) :
    ((PosPointwise.tensors.tensorMate PosDiscrete.tensors posAdjunction.{u} X K).hom (x, k) :
      DiscPos (PosComp K) × X.toPos.carrier) = (⟨PosComp.mk k⟩, x) := by
  let β := PosPointwise.tensors.tensorMate PosDiscrete.tensors posAdjunction.{u} X K
  have hβ : PosPointwise.tensors.homEquiv X K _ (posAdjunction.homEquiv _ _ β) =
      PosDiscrete.tensors.unit (posLeftFunctor.obj X) K ≫ enrichedAdjunctionHom posAdjunction X _ :=
    (PosPointwise.tensors.homEquiv X K _).apply_symm_apply _
  have h0 := congrArg (fun (f : K ⟶ PosBase.ihomObj X.toPos
      (PosBase.of (DiscPos (PosComp K) × X.toPos.carrier))) ↦ f.hom k x) hβ
  exact h0

/-- The actual corrected mate `F([1] ⊗ 1) ⟶ [1] ⊗ F(1)` is non-injective at `S = [1]`, `X = 1`
(adapted from `@Yonoha`, Hub `#2938#issuecomment-7944311414`), hence not a weak equivalence in the
trivial model structure. -/
theorem posTensorMate_not_injective :
    ¬ Function.Injective
      ((PosPointwise.tensors.tensorMate PosDiscrete.tensors posAdjunction.{u}
        ⟨posPoint⟩ posInterval).hom) := by
  intro hinj
  have h01 : (PosPointwise.tensors.tensorMate PosDiscrete.tensors posAdjunction.{u}
      ⟨posPoint⟩ posInterval).hom (PUnit.unit, ULift.up 0) =
    (PosPointwise.tensors.tensorMate PosDiscrete.tensors posAdjunction.{u}
      ⟨posPoint⟩ posInterval).hom (PUnit.unit, ULift.up 1) := by
    rw [posTensorMate_apply, posTensorMate_apply]
    exact Prod.ext (DiscPos.ext (PosComp.sound (K := posInterval.{u}) (Fin.zero_le 1))) rfl
  have heq := hinj h01
  exact Fin.zero_ne_one (congrArg (fun p : PUnit × ULift.{u} (Fin 2) ↦ p.2.down) heq)

/-- Consistently with `posTensorMate_not_injective`, the corrected mate at `S = [1]`, `X = 1` is
not a weak equivalence. -/
theorem not_weakEquivalence_posTensorMate :
    ¬ WeakEquivalence
      (PosPointwise.tensors.tensorMate PosDiscrete.tensors posAdjunction.{u}
        ⟨posPoint⟩ posInterval) := by
  intro hw
  have hIso : IsIso (PosPointwise.tensors.tensorMate PosDiscrete.tensors posAdjunction.{u}
      ⟨posPoint⟩ posInterval) :=
    (trivialModelStructure_weakEquivalence_iff PosDiscrete.{u} _).1 hw
  apply posTensorMate_not_injective.{u}
  intro a b hab
  let f := PosPointwise.tensors.tensorMate PosDiscrete.tensors posAdjunction.{u}
    ⟨posPoint⟩ posInterval
  have hcomp : PosBase.Hom.hom (f ≫ inv f) = OrderHom.id :=
    congrArg PosBase.Hom.hom (IsIso.hom_inv_id f)
  have ha : (inv f).hom (f.hom a) = a := congrArg (fun m : _ →o _ ↦ m a) hcomp
  have hb : (inv f).hom (f.hom b) = b := congrArg (fun m : _ →o _ ↦ m b) hcomp
  exact ha.symm.trans ((congrArg (inv f).hom hab).trans hb)

/-- The enriched right adjoint `posRightFunctor` is not an enriched weak equivalence on `1, [1]`
(confirming consistency with the corrected HTT Proposition A.3.1.10). -/
theorem not_posRight_enrichedWeakEquivalence :
    ¬ WeakEquivalence (posRightFunctor.{u}.map ⟨posPoint⟩ ⟨posInterval⟩) := by
  intro hw
  have hIso : IsIso (posRightFunctor.{u}.map ⟨posPoint⟩ ⟨posInterval⟩) :=
    (trivialModelStructure_weakEquivalence_iff PosBase.{u} _).1 hw
  have hle : (posEndpoint0.{u}.hom : posPoint.{u}.carrier →o posInterval.{u}.carrier) ≤
      posEndpoint1.{u}.hom :=
    fun _ ↦ Fin.zero_le 1
  have hinv_le : ((inv (posRightFunctor.{u}.map ⟨posPoint⟩ ⟨posInterval⟩)).hom
      (posEndpoint0.{u}.hom : posPoint.{u}.carrier →o posInterval.{u}.carrier) :
      DiscPos (posPoint.{u}.carrier →o posInterval.{u}.carrier)).val =
    ((inv (posRightFunctor.{u}.map ⟨posPoint⟩ ⟨posInterval⟩)).hom
      (posEndpoint1.{u}.hom : posPoint.{u}.carrier →o posInterval.{u}.carrier) :
      DiscPos (posPoint.{u}.carrier →o posInterval.{u}.carrier)).val :=
    (inv (posRightFunctor.{u}.map ⟨posPoint⟩ ⟨posInterval⟩)).hom.monotone hle
  have hcomp := congrArg PosBase.Hom.hom
    (IsIso.inv_hom_id (posRightFunctor.{u}.map ⟨posPoint⟩ ⟨posInterval⟩))
  have h0 := congrArg (fun m : (posPoint.{u}.carrier →o posInterval.{u}.carrier) →o
      (posPoint.{u}.carrier →o posInterval.{u}.carrier) ↦ m posEndpoint0.{u}.hom) hcomp
  have h1 := congrArg (fun m : (posPoint.{u}.carrier →o posInterval.{u}.carrier) →o
      (posPoint.{u}.carrier →o posInterval.{u}.carrier) ↦ m posEndpoint1.{u}.hom) hcomp
  have heq : posEndpoint0.{u}.hom = posEndpoint1.{u}.hom := by
    calc posEndpoint0.{u}.hom
        = ((inv (posRightFunctor.{u}.map ⟨posPoint⟩ ⟨posInterval⟩)).hom
            (posEndpoint0.{u}.hom : posPoint.{u}.carrier →o posInterval.{u}.carrier) :
            DiscPos (posPoint.{u}.carrier →o posInterval.{u}.carrier)).val := h0.symm
      _ = ((inv (posRightFunctor.{u}.map ⟨posPoint⟩ ⟨posInterval⟩)).hom
            (posEndpoint1.{u}.hom : posPoint.{u}.carrier →o posInterval.{u}.carrier) :
            DiscPos (posPoint.{u}.carrier →o posInterval.{u}.carrier)).val := hinv_le
      _ = posEndpoint1.{u}.hom := h1
  exact posEndpoint0_ne_posEndpoint1 (PosBase.Hom.ext heq)

/-- **Refutation of the printed reverse mate direction at `S = [1]`, `X = 1` (`@Yonoha`, Hub #2938).**
No morphism `r : [1] ⊗_D F(1) ⟶ F([1] ⊗_C 1)` commutes with both literal endpoint inclusions
`0, 1 : 1 ⟶ [1]` for any choice of unit component `u : 1 ⊗_D F(1) ⟶ F(1 ⊗_C 1)`. -/
theorem not_exists_posReverseMate_commuting_endpoints :
    ¬ ∃ (u : PosDiscrete.tensors.tensor (posLeftFunctor.obj ⟨posPoint⟩) posPoint.{u} ⟶
          posLeftFunctor.obj (PosPointwise.tensors.tensor ⟨posPoint⟩ posPoint.{u}))
        (r : PosDiscrete.tensors.tensor (posLeftFunctor.obj ⟨posPoint⟩) posInterval.{u} ⟶
          posLeftFunctor.obj (PosPointwise.tensors.tensor ⟨posPoint⟩ posInterval.{u})),
      (PosDiscrete.tensors.tensorParameter (posLeftFunctor.obj ⟨posPoint⟩)).map posEndpoint0 ≫ r =
        u ≫ posLeftFunctor.map ((PosPointwise.tensors.tensorParameter ⟨posPoint⟩).map posEndpoint0) ∧
      (PosDiscrete.tensors.tensorParameter (posLeftFunctor.obj ⟨posPoint⟩)).map posEndpoint1 ≫ r =
        u ≫ posLeftFunctor.map ((PosPointwise.tensors.tensorParameter ⟨posPoint⟩).map posEndpoint1) := by
  rintro ⟨u, r, h0, h1⟩
  have hleft :
      (PosDiscrete.tensors.tensorParameter (posLeftFunctor.obj ⟨posPoint⟩)).map posEndpoint0.{u} =
      (PosDiscrete.tensors.tensorParameter (posLeftFunctor.obj ⟨posPoint⟩)).map posEndpoint1.{u} := by
    apply (PosDiscrete.tensors.homEquiv (posLeftFunctor.obj ⟨posPoint⟩) posPoint.{u}
      (PosDiscrete.tensors.tensor (posLeftFunctor.obj ⟨posPoint⟩) posInterval.{u})).injective
    refine (PosDiscrete.tensors.homEquiv_apply _ _).trans ?_
    refine (PosDiscrete.tensors.unit_tensorParameter_map _ posEndpoint0.{u}).trans ?_
    refine Eq.trans ?_ (PosDiscrete.tensors.homEquiv_apply _ _).symm
    refine Eq.trans ?_ (PosDiscrete.tensors.unit_tensorParameter_map _ posEndpoint1.{u}).symm
    apply PosBase.hom_ext
    intro ⟨⟩
    apply DiscPos.ext
    apply OrderHom.ext
    funext x
    exact Prod.ext (DiscPos.ext (PosComp.sound (K := posInterval.{u}) (Fin.zero_le 1))) rfl
  have hright :
      u ≫ posLeftFunctor.map ((PosPointwise.tensors.tensorParameter ⟨posPoint⟩).map posEndpoint0) =
      u ≫ posLeftFunctor.map ((PosPointwise.tensors.tensorParameter ⟨posPoint⟩).map posEndpoint1) := by
    rw [← h0, ← h1, hleft]
  have hmap_pt (e : posPoint.{u} ⟶ posInterval.{u}) :
      ((PosPointwise.tensors.tensorParameter ⟨posPoint⟩).map e :
        PosPointwise.tensors.tensor ⟨posPoint⟩ posPoint.{u} ⟶
        PosPointwise.tensors.tensor ⟨posPoint⟩ posInterval.{u}) =
        (PosBase.Hom.mk ⟨fun (p : posPoint.{u}.carrier × posPoint.{u}.carrier) ↦ (p.1, e.hom p.2),
          fun _ _ (h : _ ≤ _) ↦ ⟨h.1, e.hom.monotone h.2⟩⟩ :
            PosBase.prodObj posPoint.{u} posPoint.{u} ⟶ PosBase.prodObj posPoint.{u} posInterval.{u}) := by
    apply (PosPointwise.tensors.homEquiv ⟨posPoint⟩ posPoint.{u}
      (PosPointwise.tensors.tensor ⟨posPoint⟩ posInterval.{u})).injective
    refine (PosPointwise.tensors.homEquiv_apply _ _).trans ?_
    refine (PosPointwise.tensors.unit_tensorParameter_map _ e).trans ?_
    refine Eq.trans ?_ (PosPointwise.tensors.homEquiv_apply _ _).symm
    rfl
  change u ≫ ((PosPointwise.tensors.tensorParameter ⟨posPoint⟩).map posEndpoint0 :
      PosPointwise.tensors.tensor ⟨posPoint⟩ posPoint.{u} ⟶
      PosPointwise.tensors.tensor ⟨posPoint⟩ posInterval.{u}) =
    u ≫ ((PosPointwise.tensors.tensorParameter ⟨posPoint⟩).map posEndpoint1 :
      PosPointwise.tensors.tensor ⟨posPoint⟩ posPoint.{u} ⟶
      PosPointwise.tensors.tensor ⟨posPoint⟩ posInterval.{u}) at hright
  rw [hmap_pt posEndpoint0, hmap_pt posEndpoint1] at hright
  let pt : (PosDiscrete.tensors.tensor (posLeftFunctor.obj ⟨posPoint⟩) posPoint.{u}).toPos.carrier :=
    (⟨PosComp.mk PUnit.unit⟩, PUnit.unit)
  have heq := congrArg (fun f : (PosDiscrete.tensors.tensor (posLeftFunctor.obj ⟨posPoint⟩)
      posPoint.{u} ⟶ posLeftFunctor.obj (PosPointwise.tensors.tensor ⟨posPoint⟩ posInterval.{u})) ↦
    ((f.hom pt : posPoint.{u}.carrier × posInterval.{u}.carrier).2).down) hright
  exact Fin.zero_ne_one heq

/-- **No natural reverse tensor mate `S ⊗_D F(1) ⟶ F(S ⊗_C 1)` exists at all.** -/
theorem isEmpty_posReverseMateNatTrans :
    IsEmpty
      (PosDiscrete.tensors.tensorParameter (posLeftFunctor.obj ⟨posPoint⟩) ⟶
        PosPointwise.tensors.tensorParameter ⟨posPoint⟩ ⋙ posLeftFunctor.{u}) := by
  refine ⟨fun β ↦ not_exists_posReverseMate_commuting_endpoints.{u}
    ⟨β.app posPoint, β.app posInterval, β.naturality posEndpoint0, β.naturality posEndpoint1⟩⟩

end PosEnrichedCounterexample

/-! ## Part 2: Simplicial subdivision–extension counterexample (HTT Remark A.3.1.9 & Prop A.3.1.10) -/

namespace SimplicialSdExCounterexample

open SSet
open scoped Simplicial MonoidalClosed

scoped instance (priority := 2000) ssetSelfEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

scoped instance (priority := 2000) ssetSelfEnrichedCategory :
    EnrichedCategory SSet.{u} SSet.{u} :=
  (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

local instance kanModel : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}

local instance kanMonoidal : (weakEquivalences SSet.{u}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{u}.IsMonoidal

/-- `SSet.{u}` with the Kan–Quillen model structure is a simplicial model category. -/
theorem isSimplicialModelCategory_sset : IsSimplicialModelCategory.{u} SSet.{u} := by
  have := kanQuillen_isMonoidalModelCategory.{u}
  exact isEnrichedModelCategory_iff_isSimplicialModelCategory.1 isEnrichedModelCategory_self

/-- Uncurried simplicial action of `SSet.ex` induced by `sdLastVertex`. -/
def exEnrichedUncurry (X Y : SSet.{u}) :
    SSet.ex.obj X ⊗ (ihom X).obj Y ⟶ SSet.ex.obj Y :=
  SSet.sdExAdjunction.homEquiv _ Y
    (CartesianMonoidalCategory.lift
        (SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj Y)) ≫
          SSet.sdExAdjunction.counit.app X)
        (SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj Y)) ≫
          sdLastVertex.app ((ihom X).obj Y)) ≫
      (ihom.ev X).app Y)

/-- The canonical simplicial enrichment of `SSet.ex : SSet ⥤ SSet`, induced by the natural
last-vertex transformation `sdLastVertex : SSet.sd ⟶ 𝟭 SSet`. -/
def exEnriched : EnrichedFunctor SSet.{u} SSet.{u} SSet.{u} where
  obj X := SSet.ex.obj X
  map X Y := MonoidalClosed.curry (exEnrichedUncurry X Y)
  map_id X := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply (SSet.sdExAdjunction.homEquiv _ X).symm.injective
    rw [SSet.sdExAdjunction.homEquiv_naturality_left_symm]
    change SSet.sd.map (SSet.ex.obj X ◁ eId SSet.{u} X) ≫
        (SSet.sdExAdjunction.homEquiv (SSet.ex.obj X ⊗ (ihom X).obj X) X).symm
          (exEnrichedUncurry X X) =
      (SSet.sdExAdjunction.homEquiv _ X).symm (MonoidalClosed.uncurry (eId SSet.{u} (SSet.ex.obj X)))
    dsimp only [exEnrichedUncurry]
    rw [Equiv.symm_apply_apply]
    have heid (A : SSet.{u}) :
        MonoidalClosed.uncurry (eId SSet.{u} A) = (ρ_ A).hom := by
      change MonoidalClosed.uncurry (MonoidalClosed.curry (ρ_ A).hom) = _
      exact MonoidalClosed.uncurry_curry _
    rw [heid (SSet.ex.obj X), SSet.sdExAdjunction.homEquiv_counit]
    rw [← Category.assoc]
    have hcomp :
        SSet.sd.map (SSet.ex.obj X ◁ eId SSet.{u} X) ≫
          CartesianMonoidalCategory.lift
            (SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj X)) ≫
              SSet.sdExAdjunction.counit.app X)
            (SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj X)) ≫
              sdLastVertex.app ((ihom X).obj X)) =
        (SSet.sd.map (ρ_ (SSet.ex.obj X)).hom ≫ SSet.sdExAdjunction.counit.app X) ≫
          (ρ_ X).inv ≫ (X ◁ eId SSet.{u} X) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, ← SSet.sd.map_comp_assoc,
          Functor.id_obj]
        have hf : (ρ_ X).inv ≫ (X ◁ eId SSet.{u} X) ≫
            CartesianMonoidalCategory.fst X ((ihom X).obj X) = 𝟙 X := by
          have hw : (X ◁ eId SSet.{u} X) ≫
              CartesianMonoidalCategory.fst X ((ihom X).obj X) =
              CartesianMonoidalCategory.fst X (𝟙_ SSet.{u}) :=
            CartesianMonoidalCategory.whiskerLeft_fst X (eId SSet.{u} X)
          rw [hw]
          exact Iso.inv_hom_id (ρ_ X)
        have hf' : SSet.ex.obj X ◁ eId SSet.{u} X ≫
            CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj X) =
            (ρ_ (SSet.ex.obj X)).hom :=
          CartesianMonoidalCategory.whiskerLeft_fst (SSet.ex.obj X)
            (eId SSet.{u} X : 𝟙_ SSet.{u} ⟶ (ihom X).obj X)
        rw [hf, hf', Category.comp_id]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, ← SSet.sd.map_comp_assoc,
          Functor.id_obj]
        have hsn : SSet.ex.obj X ◁ eId SSet.{u} X ≫
            CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj X) =
            CartesianMonoidalCategory.snd (SSet.ex.obj X) (𝟙_ SSet.{u}) ≫ eId SSet.{u} X :=
          CartesianMonoidalCategory.whiskerLeft_snd (SSet.ex.obj X)
            (eId SSet.{u} X : 𝟙_ SSet.{u} ⟶ (ihom X).obj X)
        have hsnX : (X ◁ eId SSet.{u} X) ≫
            CartesianMonoidalCategory.snd X ((ihom X).obj X) =
            CartesianMonoidalCategory.snd X (𝟙_ SSet.{u}) ≫ eId SSet.{u} X :=
          CartesianMonoidalCategory.whiskerLeft_snd X
            (eId SSet.{u} X : 𝟙_ SSet.{u} ⟶ (ihom X).obj X)
        rw [hsn, SSet.sd.map_comp_assoc, sdLastVertex.naturality, hsnX]
        simp only [Functor.id_map, ← Category.assoc]
        exact congrArg (· ≫ eId SSet.{u} X)
          (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
    rw [hcomp, Category.assoc, Category.assoc]
    have hev : ((ρ_ X).inv ≫ (X ◁ eId SSet.{u} X)) ≫ (ihom.ev X).app X = 𝟙 X := by
      rw [Category.assoc, ← MonoidalClosed.uncurry_eq, heid X, Iso.inv_hom_id]
    rw [hev]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  map_comp X Y Z := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply (SSet.sdExAdjunction.homEquiv _ Z).symm.injective
    rw [SSet.sdExAdjunction.homEquiv_naturality_left_symm]
    change SSet.sd.map (SSet.ex.obj X ◁ eComp SSet.{u} X Y Z) ≫
        (SSet.sdExAdjunction.homEquiv (SSet.ex.obj X ⊗ (ihom X).obj Z) Z).symm
          (exEnrichedUncurry X Z) = _
    dsimp only [exEnrichedUncurry]
    rw [Equiv.symm_apply_apply]
    have hcomp_uncurry :
        MonoidalClosed.uncurry
          ((MonoidalClosed.curry (exEnrichedUncurry X Y) ⊗ₘ
              MonoidalClosed.curry (exEnrichedUncurry Y Z)) ≫
            eComp SSet.{u} (SSet.ex.obj X) (SSet.ex.obj Y) (SSet.ex.obj Z)) =
        (α_ (SSet.ex.obj X) ((ihom X).obj Y) ((ihom Y).obj Z)).inv ≫
          exEnrichedUncurry X Y ▷ ((ihom Y).obj Z) ≫ exEnrichedUncurry Y Z := by
      rw [MonoidalClosed.uncurry_natural_left]
      change _ ≫ MonoidalClosed.uncurry (MonoidalClosed.comp _ _ _) = _
      rw [MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
        MonoidalClosed.compTranspose_eq]
      simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
        whisker_exchange_assoc]
      have h1 : SSet.ex.obj X ◁ MonoidalClosed.curry (exEnrichedUncurry X Y) ≫
          (ihom.ev (SSet.ex.obj X)).app (SSet.ex.obj Y) = exEnrichedUncurry X Y := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      have h2 : SSet.ex.obj Y ◁ MonoidalClosed.curry (exEnrichedUncurry Y Z) ≫
          (ihom.ev (SSet.ex.obj Y)).app (SSet.ex.obj Z) = exEnrichedUncurry Y Z := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      rw [← comp_whiskerRight_assoc, h1]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h2)
    change _ = (SSet.sdExAdjunction.homEquiv (SSet.ex.obj X ⊗ ((ihom X).obj Y ⊗ (ihom Y).obj Z)) Z).symm
      (MonoidalClosed.uncurry ((MonoidalClosed.curry (exEnrichedUncurry X Y) ⊗ₘ
          MonoidalClosed.curry (exEnrichedUncurry Y Z)) ≫
        eComp SSet.{u} (SSet.ex.obj X) (SSet.ex.obj Y) (SSet.ex.obj Z)))
    rw [hcomp_uncurry, SSet.sdExAdjunction.homEquiv_naturality_left_symm,
      SSet.sdExAdjunction.homEquiv_naturality_left_symm]
    have hexYZ : (SSet.sdExAdjunction.homEquiv (SSet.ex.obj Y ⊗ (ihom Y).obj Z) Z).symm
        (exEnrichedUncurry Y Z) =
      CartesianMonoidalCategory.lift
        (SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj Y) ((ihom Y).obj Z)) ≫
          SSet.sdExAdjunction.counit.app Y)
        (SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj Y) ((ihom Y).obj Z)) ≫
          sdLastVertex.app ((ihom Y).obj Z)) ≫
        (ihom.ev Y).app Z :=
      Equiv.symm_apply_apply _ _
    rw [hexYZ]
    have hcomp_ev :
        (X ◁ eComp SSet.{u} X Y Z) ≫ (ihom.ev X).app Z =
          (α_ X ((ihom X).obj Y) ((ihom Y).obj Z)).inv ≫
            ((ihom.ev X).app Y ▷ (ihom Y).obj Z) ≫ (ihom.ev Y).app Z := by
      rw [← MonoidalClosed.uncurry_eq]
      change MonoidalClosed.uncurry (MonoidalClosed.comp X Y Z) = _
      rw [MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
        MonoidalClosed.compTranspose_eq]
    have hlhs :
        SSet.sd.map (SSet.ex.obj X ◁ eComp SSet.{u} X Y Z) ≫
          CartesianMonoidalCategory.lift
            (SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj Z)) ≫
              SSet.sdExAdjunction.counit.app X)
            (SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj Z)) ≫
              sdLastVertex.app ((ihom X).obj Z)) =
        CartesianMonoidalCategory.lift
            (SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj X) _) ≫
              SSet.sdExAdjunction.counit.app X)
            (SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj X) _) ≫
              sdLastVertex.app ((ihom X).obj Y ⊗ (ihom Y).obj Z)) ≫
          (X ◁ eComp SSet.{u} X Y Z) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, ← SSet.sd.map_comp_assoc,
          Functor.id_obj]
        have hf1 : SSet.ex.obj X ◁ eComp SSet.{u} X Y Z ≫
            CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj Z) =
            CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj Y ⊗ (ihom Y).obj Z) :=
          CartesianMonoidalCategory.whiskerLeft_fst (SSet.ex.obj X) (eComp SSet.{u} X Y Z)
        have hf2 : X ◁ eComp SSet.{u} X Y Z ≫
            CartesianMonoidalCategory.fst X ((ihom X).obj Z) =
            CartesianMonoidalCategory.fst X ((ihom X).obj Y ⊗ (ihom Y).obj Z) :=
          CartesianMonoidalCategory.whiskerLeft_fst X (eComp SSet.{u} X Y Z)
        rw [hf1, hf2, CartesianMonoidalCategory.lift_fst]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, ← SSet.sd.map_comp_assoc,
          Functor.id_obj]
        have hsn1 : SSet.ex.obj X ◁ eComp SSet.{u} X Y Z ≫
            CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj Z) =
            CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj Y ⊗ (ihom Y).obj Z) ≫
              eComp SSet.{u} X Y Z :=
          CartesianMonoidalCategory.whiskerLeft_snd (SSet.ex.obj X) (eComp SSet.{u} X Y Z)
        have hsn2 : X ◁ eComp SSet.{u} X Y Z ≫
            CartesianMonoidalCategory.snd X ((ihom X).obj Z) =
            CartesianMonoidalCategory.snd X ((ihom X).obj Y ⊗ (ihom Y).obj Z) ≫
              eComp SSet.{u} X Y Z :=
          CartesianMonoidalCategory.whiskerLeft_snd X (eComp SSet.{u} X Y Z)
        rw [hsn1, SSet.sd.map_comp_assoc, sdLastVertex.naturality, hsn2,
          CartesianMonoidalCategory.lift_snd_assoc]
        rfl
    rw [← Category.assoc, hlhs, Category.assoc, hcomp_ev]
    have hrhs_fst :
        SSet.sd.map (exEnrichedUncurry X Y ▷ (ihom Y).obj Z) ≫
          SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj Y) ((ihom Y).obj Z)) ≫
            SSet.sdExAdjunction.counit.app Y =
        SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj X ⊗ (ihom X).obj Y) ((ihom Y).obj Z)) ≫
          (SSet.sdExAdjunction.homEquiv _ Y).symm (exEnrichedUncurry X Y) := by
      rw [← SSet.sd.map_comp_assoc, CartesianMonoidalCategory.whiskerRight_fst,
        SSet.sd.map_comp_assoc, SSet.sdExAdjunction.homEquiv_counit]
    have hrhs_snd :
        SSet.sd.map (exEnrichedUncurry X Y ▷ (ihom Y).obj Z) ≫
          SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj Y) ((ihom Y).obj Z)) =
        SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj X ⊗ (ihom X).obj Y) ((ihom Y).obj Z)) := by
      rw [← SSet.sd.map_comp, CartesianMonoidalCategory.whiskerRight_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ (ihom.ev Y).app Z) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        Functor.id_obj, CartesianMonoidalCategory.lift_fst]
      rw [hrhs_fst]
      have hexXY : (SSet.sdExAdjunction.homEquiv (SSet.ex.obj X ⊗ (ihom X).obj Y) Y).symm
          (exEnrichedUncurry X Y) =
        CartesianMonoidalCategory.lift
          (SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj Y)) ≫
            SSet.sdExAdjunction.counit.app X)
          (SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj Y)) ≫
            sdLastVertex.app ((ihom X).obj Y)) ≫
          (ihom.ev X).app Y :=
        Equiv.symm_apply_apply _ _
      rw [hexXY]
      simp only [← Category.assoc]
      refine congrArg (· ≫ (ihom.ev X).app Y) ?_
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [Functor.comp_obj, tensorLeft, curriedTensor_obj_obj, Functor.id_obj]
        simp only [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_fst,
          CartesianMonoidalCategory.lift_fst, ← SSet.sd.map_comp_assoc]
      · dsimp only [Functor.comp_obj, tensorLeft, curriedTensor_obj_obj, Functor.id_obj]
        simp only [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc,
          ← SSet.sd.map_comp_assoc]
        rw [SSet.sd.map_comp_assoc, sdLastVertex.naturality]
        simp only [Functor.id_map]
    · dsimp only [Functor.comp_obj, tensorLeft, curriedTensor_obj_obj, Functor.id_obj]
      simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.associator_inv_snd, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd_assoc]
      rw [← Category.assoc (SSet.sd.map (exEnrichedUncurry X Y ▷ _)) _ _, hrhs_snd,
        ← SSet.sd.map_comp_assoc]
      have hproj :
          CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj Y ⊗ (ihom Y).obj Z) ≫
            CartesianMonoidalCategory.snd ((ihom X).obj Y) ((ihom Y).obj Z) =
          (α_ (SSet.ex.obj X) ((ihom X).obj Y) ((ihom Y).obj Z)).inv ≫
            CartesianMonoidalCategory.snd (SSet.ex.obj X ⊗ (ihom X).obj Y) ((ihom Y).obj Z) := by
        simp
      rw [← hproj, SSet.sd.map_comp_assoc, sdLastVertex.naturality]
      simp only [Functor.id_map]

/-- The underlying ordinary functor of `exEnriched` is naturally isomorphic to `SSet.ex`. -/
def exEnrichedUnderlyingIso : enrichedUnderlying exEnriched.{u} ≅ SSet.ex.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    change (enrichedUnderlying exEnriched.{u}).map f ≫ 𝟙 _ = 𝟙 _ ≫ SSet.ex.map f
    rw [Category.comp_id, Category.id_comp]
    apply (eHomEquiv SSet.{u}).injective
    have hev : eHomEquiv SSet.{u} ((enrichedUnderlying exEnriched.{u}).map f) =
        eHomEquiv SSet.{u} f ≫ MonoidalClosed.curry (exEnrichedUncurry X Y) :=
      Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _
    rw [hev]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have hcur (A B : SSet.{u}) (g : A ⟶ B) :
        MonoidalClosed.uncurry (eHomEquiv SSet.{u} g) = (ρ_ A).hom ≫ g := by
      rw [enrichedOrdinaryCategorySelf_homEquiv]
      simp [MonoidalClosed.curry']
    erw [hcur (SSet.ex.obj X) (SSet.ex.obj Y) (SSet.ex.map f)]
    apply (SSet.sdExAdjunction.homEquiv _ Y).symm.injective
    rw [SSet.sdExAdjunction.homEquiv_naturality_left_symm]
    change SSet.sd.map (SSet.ex.obj X ◁ eHomEquiv SSet.{u} f) ≫
        (SSet.sdExAdjunction.homEquiv (SSet.ex.obj X ⊗ (ihom X).obj Y) Y).symm
          (exEnrichedUncurry X Y) = _
    dsimp only [exEnrichedUncurry]
    rw [Equiv.symm_apply_apply, SSet.sdExAdjunction.homEquiv_counit, SSet.sd.map_comp_assoc]
    have hnat : SSet.sd.map (SSet.ex.map f) ≫ SSet.sdExAdjunction.counit.app Y =
        SSet.sdExAdjunction.counit.app X ≫ f :=
      SSet.sdExAdjunction.counit.naturality f
    rw [hnat, ← Category.assoc]
    have h1 :
        SSet.sd.map (SSet.ex.obj X ◁ eHomEquiv SSet.{u} f) ≫
          CartesianMonoidalCategory.lift
            (SSet.sd.map (CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj Y)) ≫
              SSet.sdExAdjunction.counit.app X)
            (SSet.sd.map (CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj Y)) ≫
              sdLastVertex.app ((ihom X).obj Y)) =
        (SSet.sd.map (ρ_ (SSet.ex.obj X)).hom ≫ SSet.sdExAdjunction.counit.app X) ≫
          (ρ_ X).inv ≫ (X ◁ eHomEquiv SSet.{u} f) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, ← SSet.sd.map_comp_assoc,
          Functor.id_obj]
        have hf : (ρ_ X).inv ≫ (X ◁ eHomEquiv SSet.{u} f) ≫
            CartesianMonoidalCategory.fst X ((ihom X).obj Y) = 𝟙 X := by
          have hw : (X ◁ eHomEquiv SSet.{u} f) ≫
              CartesianMonoidalCategory.fst X ((ihom X).obj Y) =
              CartesianMonoidalCategory.fst X (𝟙_ SSet.{u}) :=
            CartesianMonoidalCategory.whiskerLeft_fst X (eHomEquiv SSet.{u} f)
          rw [hw]
          exact Iso.inv_hom_id (ρ_ X)
        have hf' : SSet.ex.obj X ◁ eHomEquiv SSet.{u} f ≫
            CartesianMonoidalCategory.fst (SSet.ex.obj X) ((ihom X).obj Y) =
            (ρ_ (SSet.ex.obj X)).hom :=
          CartesianMonoidalCategory.whiskerLeft_fst (SSet.ex.obj X)
            (eHomEquiv SSet.{u} f : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y)
        rw [hf, hf', Category.comp_id]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, ← SSet.sd.map_comp_assoc,
          Functor.id_obj]
        have hsn : SSet.ex.obj X ◁ eHomEquiv SSet.{u} f ≫
            CartesianMonoidalCategory.snd (SSet.ex.obj X) ((ihom X).obj Y) =
            CartesianMonoidalCategory.snd (SSet.ex.obj X) (𝟙_ SSet.{u}) ≫ eHomEquiv SSet.{u} f :=
          CartesianMonoidalCategory.whiskerLeft_snd (SSet.ex.obj X)
            (eHomEquiv SSet.{u} f : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y)
        have hsnX : (X ◁ eHomEquiv SSet.{u} f) ≫
            CartesianMonoidalCategory.snd X ((ihom X).obj Y) =
            CartesianMonoidalCategory.snd X (𝟙_ SSet.{u}) ≫ eHomEquiv SSet.{u} f :=
          CartesianMonoidalCategory.whiskerLeft_snd X
            (eHomEquiv SSet.{u} f : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y)
        rw [hsn, SSet.sd.map_comp_assoc, sdLastVertex.naturality, hsnX]
        simp only [Functor.id_map, ← Category.assoc]
        exact congrArg (· ≫ eHomEquiv SSet.{u} f)
          (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
    rw [h1, Category.assoc, Category.assoc]
    have hev2 : ((ρ_ X).inv ≫ (X ◁ eHomEquiv SSet.{u} f)) ≫ (ihom.ev X).app Y = f := by
      rw [Category.assoc, ← MonoidalClosed.uncurry_eq, hcur X Y f, Iso.inv_hom_id_assoc]
    rw [hev2])

/-- The adjunction `SSet.sd ⊣ enrichedUnderlying exEnriched`. -/
def sdExEnrichedAdjunction : SSet.sd.{u} ⊣ enrichedUnderlying exEnriched.{u} :=
  SSet.sdExAdjunction.{u}.ofNatIsoRight exEnrichedUnderlyingIso.{u}.symm

/-- `SSet.sd` preserves monomorphisms (cofibrations in the Kan–Quillen model structure). -/
theorem sd_map_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] : Mono (SSet.sd.map f) := by
  have hcof : Cofibration (SSet.sd.map f) := by
    rw [cofibration_iff, ← llp_eq_of_wfs (cofibrations SSet.{u}) (trivialFibrations SSet.{u})]
    intro A B p hp
    rw [← cofibrations_rlp] at hp
    have hp_mono : (monomorphisms SSet.{u}).rlp p := by
      intro U V i hi
      exact hp i ((cofibration_iff i).1 ((SSet.modelCategoryQuillen.cofibration_iff i).2 hi))
    have hex_rlp : SSet.modelCategoryQuillen.I.{u}.rlp (SSet.ex.map p) := by
      intro U V j hj
      simp only [SSet.modelCategoryQuillen.I] at hj
      have hsd_bdry (d : ℕ) : HasLiftingProperty (SSet.boundary.{u} d).ι (SSet.ex.map p) := by
        apply (SSet.sdExAdjunction.hasLiftingProperty_iff _ p).1
        have hm : Mono (SSet.sd.map (SSet.boundary.{u} d).ι) := by
          rw [← subdivisionBoundaryRightConeIso_inl d]
          have : Mono (simplicialJoinInl (SSet.sd.obj (SSet.boundary.{u} d : SSet.{u})) Δ[0]) :=
            mono_rightConeInclusion _
          exact mono_comp _ _
        exact hp_mono _ hm
      rcases hj with ⟨d⟩
      exact hsd_bdry d
    have hex_mono : (monomorphisms SSet.{u}).rlp (SSet.ex.map p) := by
      rw [SSet.rlp_monomorphisms]
      exact hex_rlp
    exact (SSet.sdExAdjunction.hasLiftingProperty_iff f p).2 (hex_mono f inferInstance)
  exact (SSet.modelCategoryQuillen.cofibration_iff _).1 hcof

/-- `SSet.sd ⊣ enrichedUnderlying exEnriched` is a Quillen adjunction for the Kan–Quillen model
structure. -/
theorem sdExQuillenAdjunction : IsQuillenAdjunction sdExEnrichedAdjunction.{u} where
  map_cofibration := fun {_ _} f hf ↦ by
    have : Mono f := (SSet.modelCategoryQuillen.cofibration_iff f).1 ((cofibration_iff f).2 hf)
    have : Mono (SSet.sd.map f) := sd_map_mono f
    exact (cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  map_trivialCofibration := fun {_ _} f hf ↦ by
    rw [mem_trivialCofibrations_iff] at hf ⊢
    have : Mono f := (SSet.modelCategoryQuillen.cofibration_iff f).1 hf.1
    have ha : SSet.anodyneExtensions f :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences f).2
        ⟨inferInstance, (weakEquivalence_iff f).1 hf.2⟩
    have hsd := anodyneExtensions_sd_map ha
    obtain ⟨hm, hw⟩ := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 hsd
    exact ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 hm, (weakEquivalence_iff _).2 hw⟩

/-- Every simplicial set is cofibrant in the Kan–Quillen model structure. -/
theorem ssetAllCofibrant (X : SSet.{u}) : IsCofibrant X := by
  rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
  infer_instance

/-- `sdLastVertex.app X` is a Kan–Quillen weak equivalence for every `X`. -/
theorem weakEquivalence_sdLastVertex (X : SSet.{u}) : WeakEquivalence (sdLastVertex.{u}.app X) := by
  apply (weakEquivalence_iff _).2
  change simplicialGeometricWeakEquivalences (sdLastVertex.{u}.app X)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact isIso_toKanHomotopyCategory_map_sdLastVertex X

/-- `exUnit.app X` is a Kan–Quillen weak equivalence for every `X`. -/
theorem weakEquivalence_exUnit (X : SSet.{u}) : WeakEquivalence (exUnit.{u}.app X) := by
  apply (weakEquivalence_iff _).2
  change simplicialGeometricWeakEquivalences (exUnit.{u}.app X)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact isIso_toKanHomotopyCategory_map_exUnit X

/-- `SSet.sd` both preserves and reflects Kan–Quillen weak equivalences. -/
theorem weakEquivalence_sd_map_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    WeakEquivalence (SSet.sd.map f) ↔ WeakEquivalence f := by
  have : WeakEquivalence (sdLastVertex.{u}.app X) := weakEquivalence_sdLastVertex X
  have : WeakEquivalence (sdLastVertex.{u}.app Y) := weakEquivalence_sdLastVertex Y
  have hn : SSet.sd.map f ≫ sdLastVertex.{u}.app Y = sdLastVertex.{u}.app X ≫ f :=
    sdLastVertex.{u}.naturality f
  constructor
  · intro hf
    have : WeakEquivalence (SSet.sd.map f ≫ sdLastVertex.{u}.app Y) := inferInstance
    rw [hn] at this
    exact weakEquivalence_of_precomp_of_fac (f := sdLastVertex.{u}.app X) (g := f) rfl
  · intro hf
    have : WeakEquivalence (sdLastVertex.{u}.app X ≫ f) := inferInstance
    rw [← hn] at this
    exact weakEquivalence_of_postcomp_of_fac (f := SSet.sd.map f) (g := sdLastVertex.{u}.app Y) rfl

/-- The counit `sd (ex Y) ⟶ Y` is a Kan–Quillen weak equivalence for every `Y`. -/
theorem weakEquivalence_sdEx_counit (Y : SSet.{u}) :
    WeakEquivalence (SSet.sdExAdjunction.{u}.counit.app Y) := by
  have hfac : SSet.sd.map (exUnit.{u}.app Y) ≫ SSet.sdExAdjunction.{u}.counit.app Y =
      sdLastVertex.{u}.app Y := by
    have h1 := Adjunction.homEquiv_counit (adj := SSet.sdExAdjunction.{u})
      (X := Y) (Y := Y) (exUnit.{u}.app Y)
    rw [exUnit_adjoint] at h1
    exact h1.symm
  have : WeakEquivalence (SSet.sd.map (exUnit.{u}.app Y)) :=
    (weakEquivalence_sd_map_iff _).2 (weakEquivalence_exUnit Y)
  have : WeakEquivalence (sdLastVertex.{u}.app Y) := weakEquivalence_sdLastVertex Y
  exact weakEquivalence_of_precomp_of_fac hfac

/-- `SSet.sd ⊣ enrichedUnderlying exEnriched` is a Quillen equivalence of simplicial model
categories. -/
theorem sdExQuillenEquivalence : sdExQuillenAdjunction.{u}.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  have hfac : SSet.sd.map (f ≫ exEnrichedUnderlyingIso.{u}.hom.app Y) ≫
      SSet.sdExAdjunction.{u}.counit.app Y =
      (sdExEnrichedAdjunction.{u}.homEquiv X Y).symm f := by
    have h1 := Adjunction.homEquiv_counit (adj := SSet.sdExAdjunction.{u})
      (X := X) (Y := Y) (f ≫ exEnrichedUnderlyingIso.{u}.hom.app Y)
    rw [← h1]
    exact (Adjunction.homEquiv_ofNatIsoRight_symm_apply (adj := SSet.sdExAdjunction.{u})
      exEnrichedUnderlyingIso.{u}.symm f).symm
  have : WeakEquivalence (SSet.sdExAdjunction.{u}.counit.app Y) := weakEquivalence_sdEx_counit Y
  have h1 : WeakEquivalence ((sdExEnrichedAdjunction.{u}.homEquiv X Y).symm f) ↔
      WeakEquivalence (SSet.sd.map (f ≫ exEnrichedUnderlyingIso.{u}.hom.app Y)) := by
    rw [← hfac]
    exact ⟨fun (_ : WeakEquivalence _) ↦
        weakEquivalence_of_postcomp_of_fac (g := SSet.sdExAdjunction.{u}.counit.app Y) rfl,
      fun (_ : WeakEquivalence _) ↦ inferInstance⟩
  rw [h1, weakEquivalence_sd_map_iff]
  have : IsIso (exEnrichedUnderlyingIso.{u}.hom.app Y) := inferInstance
  exact ⟨fun (_ : WeakEquivalence f) ↦ inferInstance,
    fun (_ : WeakEquivalence _) ↦
      weakEquivalence_of_postcomp_of_fac (g := exEnrichedUnderlyingIso.{u}.hom.app Y) rfl⟩

/-- Positive witness for the corrected HTT Remark A.3.1.9 on the non-trivial (`L = SSet.sd ≠ id`)
simplicial Quillen equivalence `SSet.sd ⊣ exEnriched`: the actual corrected mate
`sd (X ⊗ K) ⟶ sd X ⊗ K` is a Kan–Quillen weak equivalence for every `X, K`. -/
theorem sdEx_tensorMate_weakEquivalence (X K : SSet.{u}) :
    WeakEquivalence ((selfEnrichedTensors SSet.{u}).tensorMate (selfEnrichedTensors SSet.{u})
      sdExEnrichedAdjunction.{u} X K) := by
  have := ssetAllCofibrant X
  exact (selfEnrichedTensors SSet.{u}).tensorMate_weakEquivalence
    isSimplicialModelCategory_sset isSimplicialModelCategory_sset
    sdExQuillenAdjunction (selfEnrichedTensors SSet.{u}) X K

/-- Positive witness for the corrected HTT Proposition A.3.1.10 on `SSet.sd ⊣ exEnriched`:
the restriction of `exEnriched` to Kan complexes is a weak equivalence of simplicial categories. -/
theorem sdEx_bifibrantRestriction_isEnrichedWeakEquivalence :
    EnrichedModel.IsEnrichedWeakEquivalence (EnrichedModel.homotopyBase SSet.{u})
      (weakEquivalences SSet.{u})
      (sdExQuillenAdjunction.{u}.bifibrantRestriction ssetAllCofibrant) :=
  (EnrichedModel.quillenEquivalence_iff_isEnrichedWeakEquivalence_simplicial
    isSimplicialModelCategory_sset isSimplicialModelCategory_sset
    sdExQuillenAdjunction ssetAllCofibrant).1 sdExQuillenEquivalence

/-! ### Core simplicial obstruction: no `1`-simplex in `sd Δ[1]` goes from `{0}` to `{1}` -/

/-- The unique singleton chain `{0}` in `SimplexCategory.sd.obj ⦋0⦌`. -/
def sdZeroSingleton : (SimplexCategory.sd.{u}.obj ⦋0⦌) _⦋0⦌ :=
  let singleton : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 1)) :=
    { finset := {ULift.up (0 : Fin 1)}
      nonempty := Finset.singleton_nonempty _
      comparable := fun a b ↦ le_total a.val b.val }
  ComposableArrows.mk₀ singleton

/-- The unique vertex of `SSet.sd.obj Δ[0]`. -/
def sdZeroVertex : (SSet.sd.{u}.obj (Δ[0] : SSet.{u})) _⦋0⦌ :=
  (stdSimplex.sdIso.{u}.app ⦋0⦌).inv.app (op ⦋0⦌) sdZeroSingleton

private theorem sdZero_subsingleton : Subsingleton ((SSet.sd.{u}.obj (Δ[0] : SSet.{u})) _⦋0⦌) := by
  constructor
  intro a b
  have hsub : Subsingleton ((SimplexCategory.sd.{u}.obj ⦋0⦌) _⦋0⦌) := by
    have : Subsingleton (SimplexCategory.toPartOrd.{u}.obj ⦋0⦌) :=
      inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))
    constructor
    intro x y
    apply ComposableArrows.ext₀
    apply PartialOrder.NonemptyFiniteChains.ext
    ext i
    obtain ⟨j, hj⟩ := (x.obj 0).nonempty
    obtain ⟨k, hk⟩ := (y.obj 0).nonempty
    have hij : i = j := Subsingleton.elim _ _
    have hik : i = k := Subsingleton.elim _ _
    exact iff_of_true (hij ▸ hj) (hik ▸ hk)
  have heq : (stdSimplex.sdIso.{u}.app ⦋0⦌).hom.app (op ⦋0⦌) a =
      (stdSimplex.sdIso.{u}.app ⦋0⦌).hom.app (op ⦋0⦌) b := Subsingleton.elim _ _
  have hinv := congrArg ((stdSimplex.sdIso.{u}.app ⦋0⦌).inv.app (op ⦋0⦌)) heq
  have hl (z : (SSet.sd.{u}.obj (Δ[0] : SSet.{u})) _⦋0⦌) :
      (stdSimplex.sdIso.{u}.app ⦋0⦌).inv.app (op ⦋0⦌)
        ((stdSimplex.sdIso.{u}.app ⦋0⦌).hom.app (op ⦋0⦌) z) = z := by
    change ((stdSimplex.sdIso.{u}.app ⦋0⦌).hom ≫ (stdSimplex.sdIso.{u}.app ⦋0⦌).inv).app _ z = z
    rw [Iso.hom_inv_id]
    rfl
  rwa [hl a, hl b] at hinv

private theorem sd_map_delta_apply_zero (i : Fin 2) :
    (((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌)
      ((SSet.sd.map (stdSimplex.δ.{u} i)).app (op ⦋0⦌) sdZeroVertex)).obj 0 :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))) =
    ({ finset := {ULift.up (i.succAbove (0 : Fin 1))}
       nonempty := Finset.singleton_nonempty _
       comparable := fun a b ↦ le_total a.val b.val } :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))) := by
  have hnat := stdSimplex.sdIso.{u}.hom.naturality (SimplexCategory.δ i)
  have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌)) sdZeroVertex
  have hcancel :
      (stdSimplex.sdIso.{u}.app ⦋0⦌).hom.app (op ⦋0⦌) sdZeroVertex = sdZeroSingleton := by
    change ((stdSimplex.sdIso.{u}.app ⦋0⦌).inv ≫ (stdSimplex.sdIso.{u}.app ⦋0⦌).hom).app _ _ = _
    rw [Iso.inv_hom_id]
    rfl
  change (((SSet.sd.map (stdSimplex.δ.{u} i) ≫ (stdSimplex.sdIso.{u}.app ⦋1⦌).hom).app (op ⦋0⦌)
    sdZeroVertex).obj 0 : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))) = _
  erw [happ]
  rw [comp_app, types_comp_apply]
  erw [hcancel]
  have hmem (x : ULift.{u} (Fin 2)) :
      x ∈ (((SimplexCategory.sd.{u}.map (SimplexCategory.δ i)).app (op ⦋0⦌)
        sdZeroSingleton).obj 0 : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))).finset ↔
        x = ULift.up (i.succAbove (0 : Fin 1)) := by
    erw [PartialOrder.NonemptyFiniteChains.mem_map_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : (a : ULift.{u} (Fin 1)) = ULift.up (0 : Fin 1) := Finset.mem_singleton.1 ha
      subst ha'
      rfl
    · rintro rfl
      exact ⟨ULift.up (0 : Fin 1), Finset.mem_singleton_self _, rfl⟩
  apply PartialOrder.NonemptyFiniteChains.ext
  ext x
  exact (hmem x).trans Finset.mem_singleton.symm

/-- There is no morphism `φ : Δ[1] ⟶ sd Δ[1]` sending vertex `0` to `sd(δ 1)(sdZeroVertex)` and
vertex `1` to `sd(δ 0)(sdZeroVertex)`, because in `sd Δ[1]` the `1`-simplices are subset
inclusions `A ⊆ B` of nonempty subsets of `{0, 1}`, and `{0} ⊈ {1}`. -/
theorem not_exists_sd_edge_zero_to_one :
    ¬ ∃ φ : (Δ[1] : SSet.{u}) ⟶ SSet.sd.obj (Δ[1] : SSet.{u}),
      (stdSimplex.δ.{u} 1 ≫ φ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (SSet.sd.map (stdSimplex.δ.{u} 1)).app (op ⦋0⦌) sdZeroVertex ∧
      (stdSimplex.δ.{u} 0 ≫ φ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (SSet.sd.map (stdSimplex.δ.{u} 0)).app (op ⦋0⦌) sdZeroVertex := by
  rintro ⟨φ, h0, h1⟩
  let σ : (SimplexCategory.sd.{u}.obj ⦋1⦌) _⦋1⦌ :=
    (φ ≫ (stdSimplex.sdIso.{u}.app ⦋1⦌).hom).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))
  have hle : σ.obj 0 ≤ σ.obj 1 := leOfHom (σ.map (homOfLE (Fin.zero_le 1)))
  have hobj0 : σ.obj 0 =
      ((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌)
        ((SSet.sd.map (stdSimplex.δ.{u} 1)).app (op ⦋0⦌) sdZeroVertex)).obj 0 := by
    have hnat := NatTrans.naturality_apply (φ ≫ (stdSimplex.sdIso.{u}.app ⦋1⦌).hom)
      (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv (𝟙 _))
    have hsrc : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv (𝟙 _)) =
        (stdSimplex.δ.{u} 1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hsrc] at hnat
    have hev : (SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.δ (1 : Fin 2)).op σ =
        ((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌))
          ((SSet.sd.map (stdSimplex.δ.{u} 1)).app (op ⦋0⦌) sdZeroVertex) := by
      rw [← h0]; exact hnat.symm
    exact congrArg (fun c ↦ c.obj 0) hev
  have hobj1 : σ.obj 1 =
      ((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌)
        ((SSet.sd.map (stdSimplex.δ.{u} 0)).app (op ⦋0⦌) sdZeroVertex)).obj 0 := by
    have hnat := NatTrans.naturality_apply (φ ≫ (stdSimplex.sdIso.{u}.app ⦋1⦌).hom)
      (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv (𝟙 _))
    have hsrc : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv (𝟙 _)) =
        (stdSimplex.δ.{u} 0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hsrc] at hnat
    have hev : (SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.δ (0 : Fin 2)).op σ =
        ((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌))
          ((SSet.sd.map (stdSimplex.δ.{u} 0)).app (op ⦋0⦌) sdZeroVertex) := by
      rw [← h1]; exact hnat.symm
    exact congrArg (fun c ↦ c.obj 0) hev
  rw [hobj0, hobj1] at hle
  change ((((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌)
      ((SSet.sd.map (stdSimplex.δ.{u} 1)).app (op ⦋0⦌) sdZeroVertex)).obj 0 :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))) ≤
    (((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌)
      ((SSet.sd.map (stdSimplex.δ.{u} 0)).app (op ⦋0⦌) sdZeroVertex)).obj 0 :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2)))) at hle
  rw [sd_map_delta_apply_zero 1, sd_map_delta_apply_zero 0] at hle
  have hmem : ULift.up ((1 : Fin 2).succAbove 0) ∈ ({ULift.up ((0 : Fin 2).succAbove 0)} : Finset _) :=
    hle (Finset.mem_singleton_self _)
  rw [Finset.mem_singleton] at hmem
  have h01 : (0 : Fin 2) = 1 := congrArg ULift.down hmem
  exact Fin.zero_ne_one h01

/-- **Refutation of the printed p. 854 enriched action of `F` in the simplicial setting.**
The left Quillen equivalence `SSet.sd` admits no `SSet`-enriched functor structure. -/
theorem not_exists_enrichedFunctor_sd :
    ¬ ∃ F' : EnrichedFunctor SSet.{u} SSet.{u} SSet.{u},
      Nonempty (enrichedUnderlying F' ≅ SSet.sd.{u}) := by
  rintro ⟨F', ⟨e⟩⟩
  let f : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj (Δ[1] : SSet.{u}) :=
    MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[1])
  let g : (Δ[1] : SSet.{u}) ⟶
      (ihom (SSet.sd.obj (Δ[0] : SSet.{u}))).obj (SSet.sd.obj (Δ[1] : SSet.{u})) :=
    f ≫ F'.map Δ[0] Δ[1] ≫
      eHomWhiskerLeft SSet.{u} (F'.obj Δ[0]) (e.hom.app Δ[1]) ≫
      eHomWhiskerRight SSet.{u} (e.inv.app Δ[0]) (SSet.sd.obj Δ[1])
  let φ : (Δ[1] : SSet.{u}) ⟶ SSet.sd.obj (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (SSet.const sdZeroVertex) (𝟙 (Δ[1] : SSet.{u})) ≫
      MonoidalClosed.uncurry g
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  have hstep (i : Fin 2) :
      (stdSimplex.δ.{u} i ≫ φ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (SSet.sd.map (stdSimplex.δ.{u} i)).app (op ⦋0⦌) sdZeroVertex := by
    have hδ : stdSimplex.δ.{u} i ≫ f = e0.hom ≫ eHomEquiv SSet.{u} (stdSimplex.δ.{u} i) := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_left, enrichedOrdinaryCategorySelf_homEquiv]
      simp only [MonoidalClosed.curry', MonoidalClosed.uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_snd]
      rw [← Category.assoc]
      exact congrArg (· ≫ stdSimplex.δ.{u} i) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hcomp : stdSimplex.δ.{u} i ≫ g =
        e0.hom ≫ eHomEquiv SSet.{u} (SSet.sd.map (stdSimplex.δ.{u} i)) := by
      dsimp only [g]
      rw [← Category.assoc, hδ, Category.assoc]
      congr 1
      have h1 : eHomEquiv SSet.{u} (stdSimplex.δ.{u} i) ≫ F'.map Δ[0] Δ[1] =
          eHomEquiv SSet.{u} ((enrichedUnderlying F').map (stdSimplex.δ.{u} i)) :=
        (Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _).symm
      rw [← Category.assoc, ← Category.assoc, h1, ← eHomEquiv_comp_eHomWhiskerLeft,
        ← eHomEquiv_comp_eHomWhiskerRight]
      congr 1
      rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
    have hφ : stdSimplex.δ.{u} i ≫ φ =
        SSet.const sdZeroVertex ≫ SSet.sd.map (stdSimplex.δ.{u} i) := by
      dsimp only [φ]
      rw [← Category.assoc]
      have hl : stdSimplex.δ.{u} i ≫
          CartesianMonoidalCategory.lift (SSet.const sdZeroVertex) (𝟙 (Δ[1] : SSet.{u})) =
          CartesianMonoidalCategory.lift (SSet.const sdZeroVertex) (𝟙 (Δ[0] : SSet.{u})) ≫
            (SSet.sd.obj Δ[0] ◁ stdSimplex.δ.{u} i) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      rw [hl, Category.assoc, ← MonoidalClosed.uncurry_natural_left, hcomp,
        MonoidalClosed.uncurry_natural_left, enrichedOrdinaryCategorySelf_homEquiv]
      simp [MonoidalClosed.curry']
    rw [hφ]
    simp [SSet.const_app]
  exact not_exists_sd_edge_zero_to_one.{u} ⟨φ, hstep 1, hstep 0⟩

/-- **Refutation of the printed reverse mate direction in HTT Remark A.3.1.9 at `X = Δ[0]`, `K = Δ[1]`.**
Even for a single pair `(Δ[0], Δ[1])`, no morphism `sd Δ[0] ⊗ Δ[1] ⟶ sd (Δ[0] ⊗ Δ[1])` commutes
with both literal endpoint inclusions `δ 1, δ 0 : Δ[0] ⟶ Δ[1]`. -/
theorem not_exists_sdReverseMate_commuting_endpoints :
    let T := selfEnrichedTensors SSet.{u}
    ¬ ∃ (u : T.tensor (SSet.sd.obj (Δ[0] : SSet.{u})) Δ[0] ⟶
          SSet.sd.obj (T.tensor (Δ[0] : SSet.{u}) Δ[0]))
        (r : T.tensor (SSet.sd.obj (Δ[0] : SSet.{u})) Δ[1] ⟶
          SSet.sd.obj (T.tensor (Δ[0] : SSet.{u}) Δ[1])),
      (T.tensorParameter (SSet.sd.obj Δ[0])).map (stdSimplex.δ.{u} 1) ≫ r =
        u ≫ SSet.sd.map ((T.tensorParameter (Δ[0] : SSet.{u})).map (stdSimplex.δ.{u} 1)) ∧
      (T.tensorParameter (SSet.sd.obj Δ[0])).map (stdSimplex.δ.{u} 0) ≫ r =
        u ≫ SSet.sd.map ((T.tensorParameter (Δ[0] : SSet.{u})).map (stdSimplex.δ.{u} 0)) := by
  intro T
  rintro ⟨u, r, h0, h1⟩
  have hparam (X : SSet.{u}) {K L : SSet.{u}} (k : K ⟶ L) :
      ((T.tensorParameter X).map k : X ⊗ K ⟶ X ⊗ L) = X ◁ k := by
    apply (T.homEquiv X K (X ⊗ L)).injective
    refine (T.homEquiv_apply _ _).trans ?_
    refine (T.unit_tensorParameter_map X k).trans ?_
    refine Eq.trans ?_ (T.homEquiv_apply _ _).symm
    change k ≫ MonoidalClosed.curry (𝟙 (X ⊗ L)) =
      MonoidalClosed.curry (𝟙 (X ⊗ K)) ≫ eHomWhiskerLeft SSet.{u} X (X ◁ k)
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      Category.comp_id, Category.id_comp]
  have h0' : (SSet.sd.obj Δ[0] ◁ stdSimplex.δ.{u} 1) ≫ r =
      u ≫ SSet.sd.map ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ.{u} 1) := by
    change (T.tensorParameter (SSet.sd.obj Δ[0])).map (stdSimplex.δ.{u} 1) ≫ r =
      u ≫ SSet.sd.map ((T.tensorParameter (Δ[0] : SSet.{u})).map (stdSimplex.δ.{u} 1)) at h0
    rwa [hparam, hparam] at h0
  have h1' : (SSet.sd.obj Δ[0] ◁ stdSimplex.δ.{u} 0) ≫ r =
      u ≫ SSet.sd.map ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ.{u} 0) := by
    change (T.tensorParameter (SSet.sd.obj Δ[0])).map (stdSimplex.δ.{u} 0) ≫ r =
      u ≫ SSet.sd.map ((T.tensorParameter (Δ[0] : SSet.{u})).map (stdSimplex.δ.{u} 0)) at h1
    rwa [hparam, hparam] at h1
  let u' : SSet.sd.obj (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ SSet.sd.obj ((Δ[0] : SSet.{u}) ⊗ Δ[0]) := u
  let r' : SSet.sd.obj (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ SSet.sd.obj ((Δ[0] : SSet.{u}) ⊗ Δ[1]) := r
  let φ : (Δ[1] : SSet.{u}) ⟶ SSet.sd.obj (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (SSet.const sdZeroVertex) (𝟙 (Δ[1] : SSet.{u})) ≫
      r' ≫ SSet.sd.map (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[1])
  have := sdZero_subsingleton.{u}
  have hend (i : Fin 2)
      (hi : (SSet.sd.obj Δ[0] ◁ stdSimplex.δ.{u} i) ≫ r' =
        u' ≫ SSet.sd.map ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ.{u} i)) :
      (stdSimplex.δ.{u} i ≫ φ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (SSet.sd.map (stdSimplex.δ.{u} i)).app (op ⦋0⦌) sdZeroVertex := by
    have hstep : stdSimplex.δ.{u} i ≫ φ =
        CartesianMonoidalCategory.lift (SSet.const sdZeroVertex) (𝟙 (Δ[0] : SSet.{u})) ≫
          u' ≫ SSet.sd.map (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[0]) ≫
          SSet.sd.map (stdSimplex.δ.{u} i) := by
      dsimp only [φ]
      rw [← Category.assoc]
      have hl : stdSimplex.δ.{u} i ≫
          CartesianMonoidalCategory.lift (SSet.const sdZeroVertex) (𝟙 (Δ[1] : SSet.{u})) =
          CartesianMonoidalCategory.lift (SSet.const sdZeroVertex) (𝟙 (Δ[0] : SSet.{u})) ≫
            (SSet.sd.obj Δ[0] ◁ stdSimplex.δ.{u} i) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      rw [hl, Category.assoc]
      rw [← Category.assoc (SSet.sd.obj Δ[0] ◁ stdSimplex.δ.{u} i) r' _, hi, Category.assoc]
      congr 1
      rw [← SSet.sd.map_comp, CartesianMonoidalCategory.whiskerLeft_snd, SSet.sd.map_comp]
    rw [hstep]
    simp only [comp_app, types_comp_apply]
    exact congrArg ((SSet.sd.map (stdSimplex.δ.{u} i)).app (op ⦋0⦌))
      (Subsingleton.elim (α := (SSet.sd.obj (Δ[0] : SSet.{u})) _⦋0⦌) _ _)
  exact not_exists_sd_edge_zero_to_one.{u} ⟨φ, hend 1 h0', hend 0 h1'⟩

/-- **No natural reverse tensor mate `K ⊗ sd Δ[0] ⟶ sd (K ⊗ Δ[0])` exists even for simplicial
model categories.** -/
theorem isEmpty_sdReverseMateNatTrans :
    let T := selfEnrichedTensors SSet.{u}
    IsEmpty
      (T.tensorParameter (SSet.sd.obj (Δ[0] : SSet.{u})) ⟶
        T.tensorParameter (Δ[0] : SSet.{u}) ⋙ SSet.sd.{u}) := by
  intro T
  refine ⟨fun β ↦ not_exists_sdReverseMate_commuting_endpoints.{u}
    ⟨β.app Δ[0], β.app Δ[1], β.naturality (stdSimplex.δ.{u} 1),
      β.naturality (stdSimplex.δ.{u} 0)⟩⟩

end SimplicialSdExCounterexample

/-! ## Part 3: Formal statements and refutations of the printed HTT §A.3.1 passages -/

open scoped SimplicialSdExCounterexample

/-- The printed p. 854 assumption that, for a Quillen adjunction `(F, G)` between `S`-enriched
model categories with `G` enriched (even restricted to Quillen equivalences with every object of
`C` cofibrant), the left adjoint `F` admits an `S`-enriched action. -/
def PrintedEnrichedLeftAdjointEnrichmentStatement : Prop :=
  ∀ (S : Type (u + 1)) [Category.{u} S] [MonoidalCategory S] [ModelCategory S]
    [IsMonoidalModelCategory S]
    (C : Type (u + 1)) [Category.{u} C] [ModelCategory C] [EnrichedOrdinaryCategory S C]
    (D : Type (u + 1)) [Category.{u} D] [ModelCategory D] [EnrichedOrdinaryCategory S D]
    (_hC : IsEnrichedModelCategory S C) (_hD : IsEnrichedModelCategory S D)
    (F : C ⥤ D) (G : EnrichedFunctor S D C) (adj : F ⊣ enrichedUnderlying G)
    (q : IsQuillenAdjunction adj) (_hq : q.WeakEquivalenceCriterion)
    (_allCof : ∀ X : C, IsCofibrant X),
      ∃ F' : EnrichedFunctor S C D, Nonempty (enrichedUnderlying F' ≅ F)

/-- **Refutation of the printed p. 854 enriched action of `F`** (via `@Yonoha`'s `Pos`-enriched
counterexample, Hub `#2938#issuecomment-7944311414`). -/
theorem not_printedEnrichedLeftAdjointEnrichmentStatement :
    ¬ PrintedEnrichedLeftAdjointEnrichmentStatement.{u} := fun h ↦
  PosEnrichedCounterexample.not_exists_enrichedFunctor_posLeft.{u}
    (h PosEnrichedCounterexample.PosBase.{u}
      PosEnrichedCounterexample.PosPointwise.{u}
      PosEnrichedCounterexample.PosDiscrete.{u}
      PosEnrichedCounterexample.PosPointwise.isEnrichedModelCategory
      PosEnrichedCounterexample.PosDiscrete.isEnrichedModelCategory
      PosEnrichedCounterexample.posLeftFunctor
      PosEnrichedCounterexample.posRightFunctor
      PosEnrichedCounterexample.posAdjunction
      PosEnrichedCounterexample.posQuillenAdjunction
      PosEnrichedCounterexample.posQuillenEquivalence
      PosEnrichedCounterexample.posAllCofibrant)

/-- The printed tensor-mate direction `β_{X,S} : S ⊗ F(X) ⟶ F(S ⊗ X)` of
[HTT §A.3.1, p. 854–855](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873) and
**Proposition A.3.1.10**, asserting that an enriched right adjoint `G` of a Quillen adjunction
`(F, G)` (even restricted to Quillen equivalences with all objects of `C` cofibrant) induces a
natural transformation `(- ⊗_D F(X)) ⟶ F(- ⊗_C X)` in the enriching parameter. -/
def PrintedEnrichedReverseTensorMateStatement : Prop :=
  ∀ (S : Type (u + 1)) [Category.{u} S] [MonoidalCategory S] [ModelCategory S]
    [IsMonoidalModelCategory S]
    (C : Type (u + 1)) [Category.{u} C] [ModelCategory C] [EnrichedOrdinaryCategory S C]
    (D : Type (u + 1)) [Category.{u} D] [ModelCategory D] [EnrichedOrdinaryCategory S D]
    (_hC : IsEnrichedModelCategory S C) (_hD : IsEnrichedModelCategory S D)
    (F : C ⥤ D) (G : EnrichedFunctor S D C) (adj : F ⊣ enrichedUnderlying G)
    (q : IsQuillenAdjunction adj) (_hq : q.WeakEquivalenceCriterion)
    (_allCof : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors S C) (T' : EnrichedTensors S D)
    (X : C) [IsCofibrant X],
      Nonempty (T'.tensorParameter (F.obj X) ⟶ T.tensorParameter X ⋙ F)

/-- **The literal printed tensor-mate direction `β_{X,S} : S ⊗ F(X) ⟶ F(S ⊗ X)` of HTT pp. 854–855
and Proposition A.3.1.10 is false** (via `@Yonoha`'s `Pos`-enriched counterexample, Hub
`#2938#issuecomment-7944311414`). -/
theorem not_printedEnrichedReverseTensorMateStatement :
    ¬ PrintedEnrichedReverseTensorMateStatement.{u} := fun h ↦ by
  have : IsCofibrant (⟨PosEnrichedCounterexample.posPoint.{u}⟩ :
      PosEnrichedCounterexample.PosPointwise.{u}) :=
    PosEnrichedCounterexample.posAllCofibrant _
  obtain ⟨β⟩ := h PosEnrichedCounterexample.PosBase.{u}
    PosEnrichedCounterexample.PosPointwise.{u}
    PosEnrichedCounterexample.PosDiscrete.{u}
    PosEnrichedCounterexample.PosPointwise.isEnrichedModelCategory
    PosEnrichedCounterexample.PosDiscrete.isEnrichedModelCategory
    PosEnrichedCounterexample.posLeftFunctor
    PosEnrichedCounterexample.posRightFunctor
    PosEnrichedCounterexample.posAdjunction
    PosEnrichedCounterexample.posQuillenAdjunction
    PosEnrichedCounterexample.posQuillenEquivalence
    PosEnrichedCounterexample.posAllCofibrant
    PosEnrichedCounterexample.PosPointwise.tensors
    PosEnrichedCounterexample.PosDiscrete.tensors
    ⟨PosEnrichedCounterexample.posPoint.{u}⟩
  exact PosEnrichedCounterexample.isEmpty_posReverseMateNatTrans.false β

/-- The printed p. 854 enriched-left-adjoint assumption specialized to simplicial model categories. -/
def PrintedSimplicialLeftAdjointEnrichmentStatement : Prop :=
  ∀ (C : Type (u + 1)) [Category.{u} C] [ModelCategory C] [EnrichedOrdinaryCategory SSet.{u} C]
    (D : Type (u + 1)) [Category.{u} D] [ModelCategory D] [EnrichedOrdinaryCategory SSet.{u} D]
    (_hC : IsSimplicialModelCategory.{u} C) (_hD : IsSimplicialModelCategory.{u} D)
    (F : C ⥤ D) (G : EnrichedFunctor SSet.{u} D C) (adj : F ⊣ enrichedUnderlying G)
    (q : IsQuillenAdjunction adj) (_hq : q.WeakEquivalenceCriterion)
    (_allCof : ∀ X : C, IsCofibrant X),
      ∃ F' : EnrichedFunctor SSet.{u} C D, Nonempty (enrichedUnderlying F' ≅ F)

/-- **Refutation of the printed p. 854 enriched action of `F` even for simplicial model categories**
(via `SSet.sd ⊣ SSet.ex`). -/
theorem not_printedSimplicialLeftAdjointEnrichmentStatement :
    ¬ PrintedSimplicialLeftAdjointEnrichmentStatement.{u} := fun h ↦
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  SimplicialSdExCounterexample.not_exists_enrichedFunctor_sd.{u}
    (h SSet.{u} SSet.{u}
      SimplicialSdExCounterexample.isSimplicialModelCategory_sset
      SimplicialSdExCounterexample.isSimplicialModelCategory_sset
      SSet.sd.{u}
      SimplicialSdExCounterexample.exEnriched.{u}
      SimplicialSdExCounterexample.sdExEnrichedAdjunction.{u}
      SimplicialSdExCounterexample.sdExQuillenAdjunction.{u}
      SimplicialSdExCounterexample.sdExQuillenEquivalence.{u}
      SimplicialSdExCounterexample.ssetAllCofibrant)

/-- The printed statement of
[HTT Remark A.3.1.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873) (printed p. 855)
with the printed tensor-mate direction `β_{X,K} : K ⊗ F(X) ⟶ F(K ⊗ X)` (even restricted to
Quillen equivalences with all objects of `C` cofibrant). -/
def PrintedSimplicialReverseTensorMateStatement : Prop :=
  ∀ (C : Type (u + 1)) [Category.{u} C] [ModelCategory C] [EnrichedOrdinaryCategory SSet.{u} C]
    (D : Type (u + 1)) [Category.{u} D] [ModelCategory D] [EnrichedOrdinaryCategory SSet.{u} D]
    (_hC : IsSimplicialModelCategory.{u} C) (_hD : IsSimplicialModelCategory.{u} D)
    (F : C ⥤ D) (G : EnrichedFunctor SSet.{u} D C) (adj : F ⊣ enrichedUnderlying G)
    (q : IsQuillenAdjunction adj) (_hq : q.WeakEquivalenceCriterion)
    (_allCof : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors SSet.{u} C) (T' : EnrichedTensors SSet.{u} D)
    (X : C) [IsCofibrant X],
      ∃ β : T'.tensorParameter (F.obj X) ⟶ T.tensorParameter X ⋙ F,
        ∀ K : SSet.{u}, WeakEquivalence (β.app K)

/-- **The literal printed tensor-mate direction of HTT Remark A.3.1.9 (and Proposition A.3.1.10 in
the simplicial case) is false**: for the simplicial Quillen equivalence `SSet.sd ⊣ SSet.ex`, no
natural reverse mate `K ⊗ sd Δ[0] ⟶ sd (K ⊗ Δ[0])` exists at all. -/
theorem not_printedSimplicialReverseTensorMateStatement :
    ¬ PrintedSimplicialReverseTensorMateStatement.{u} := fun h ↦ by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have : IsCofibrant (Δ[0] : SSet.{u}) := SimplicialSdExCounterexample.ssetAllCofibrant _
  obtain ⟨β, -⟩ := h SSet.{u} SSet.{u}
    SimplicialSdExCounterexample.isSimplicialModelCategory_sset
    SimplicialSdExCounterexample.isSimplicialModelCategory_sset
    SSet.sd.{u}
    SimplicialSdExCounterexample.exEnriched.{u}
    SimplicialSdExCounterexample.sdExEnrichedAdjunction.{u}
    SimplicialSdExCounterexample.sdExQuillenAdjunction.{u}
    SimplicialSdExCounterexample.sdExQuillenEquivalence.{u}
    SimplicialSdExCounterexample.ssetAllCofibrant
    (selfEnrichedTensors SSet.{u})
    (selfEnrichedTensors SSet.{u})
    (Δ[0] : SSet.{u})
  exact SimplicialSdExCounterexample.isEmpty_sdReverseMateNatTrans.false β

end HigherToposTheory

end
