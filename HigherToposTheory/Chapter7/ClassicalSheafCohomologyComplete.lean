module

public import HigherToposTheory.Chapter1.SimplicialGroupFibrations
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
public import HigherToposTheory.Chapter7.SheafCohomologyInjectiveComparison
public import HigherToposTheory.Chapter7.SpacesConnectivity
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Data.ZMod.Basic

import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Dold–Kan, Moore homotopy-group, connecting-map, and connectivity-direction continuation for HTT Remark 7.2.2.17

This module implements the self-contained Dold–Kan, arbitrary-site global sections, Moore
normalization ↔ Book `SimplicialHomotopyGroup`, path-space homotopy fibre / connecting-map, and
Clause (2) connectivity-direction continuation for
[HTT Remark 7.2.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=747)
(April 9, 2017, printed pp. 729–730 / PDF pp. 747–748), building on
`HigherToposTheory.Chapter7.SheafCohomologyInjectiveComparison` without duplicating unmerged
work on HTT Proposition 7.2.2.12.

## Attribution

The mathematical constructions and counterexamples formalized in this module follow the three
source-level mathematical handoffs by `@Yonoha` on Hub issue `#3920`:

* Arbitrary-site global sections `Γ_P` / `Γ_1` without a terminal site object, injective-sheaf to
  injective-presheaf coinduction splitting `iI ⟶ ∏_v R_v(I(v))`, brutal lower truncation
  filtration of the truncated injective resolution complex `D_n`, and the Moore normalization
  identification with the Book's `SimplicialHomotopyGroup`:
  [`#3920#issuecomment-8021472441`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3920#issuecomment-8021472441).
* Clause (2) connectivity direction (`F ⟶ 1`, not the basepoint `p : 1 ⟶ F`) and the `B(ℤ/2)`
  counterexample on `spaces`:
  [`#3920#issuecomment-8021637646`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3920#issuecomment-8021637646).
* Explicit horseshoe connecting chain map `f : D_n(C) ⟶ D_{n+1}(A)`, contractible path complex
  `P(T)` with positive-degree surjectivity giving a Kan fibration after Dold–Kan, strict chain
  isomorphism `D_n(B) ≅ D_n(C) ×_T P(T)` over `D_n(C)`, splitting-change chain homotopy, and the
  `B(C₂)` moving test (`0 → C₂ → ℤ/4 → C₂ → 0` with sign vs trivial action):
  [`#3920#issuecomment-8040434721`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3920#issuecomment-8040434721).

## Scope note

This module does **not** construct the general `∞`-topos Eilenberg–MacLane functor `K(-, n)`
(HTT Proposition 7.2.2.12) or the coherent simplicial-presheaf-to-`Shv(N(C))` mapping-space
comparison adapters; `docs/ledger.csv` therefore keeps row `7.2.2.17` as `planned`.
-/

public section

open CategoryTheory Category Limits Opposite SSet
open HigherToposTheory.SheafCohomologyInjectiveComparison
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge)
open scoped Simplicial SSet.modelCategoryQuillen ZeroObject

namespace HigherToposTheory.ClassicalSheafCohomologyComplete

noncomputable section

/-! ### Section 1: Arbitrary-site global sections `Γ_P`, `Sheaf.Γ`, and injective coinduction splitting -/

section ArbitrarySiteGlobalSections

universe v

variable {C : Type v} [SmallCategory.{v} C]

/-- A natural transformation `P ⟶ B ⋙ forget AddCommGrpCat` from a discrete presheaf
`P : Cᵒᵖ ⥤ Type v` to an abelian presheaf `B : Cᵒᵖ ⥤ AddCommGrpCat.{v}`
(`#3920#issuecomment-8021472441` §1). -/
@[ext]
structure DiscretePresheafSection (P : Cᵒᵖ ⥤ Type v) (B : Cᵒᵖ ⥤ AddCommGrpCat.{v}) where
  /-- Section value at `U` on `p ∈ P(U)`. -/
  app : ∀ U : Cᵒᵖ, P.obj U → B.obj U
  /-- Naturality along morphisms in `Cᵒᵖ`. -/
  naturality : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.obj U), B.map f (app U p) = app V (P.map f p)

namespace DiscretePresheafSection

variable {P : Cᵒᵖ ⥤ Type v} {B : Cᵒᵖ ⥤ AddCommGrpCat.{v}}

/-- Pointwise zero on `DiscretePresheafSection P B`. -/
@[expose, instance_reducible]
def instZero : Zero (DiscretePresheafSection P B) where
  zero :=
    { app := fun _ _ ↦ 0
      naturality := fun f _ ↦ map_zero (B.map f).hom }

/-- Pointwise addition on `DiscretePresheafSection P B`. -/
@[expose, instance_reducible]
def instAdd : Add (DiscretePresheafSection P B) where
  add s t :=
    { app := fun U p ↦ s.app U p + t.app U p
      naturality := fun f p ↦ by rw [map_add, s.naturality f p, t.naturality f p] }

/-- Pointwise negation on `DiscretePresheafSection P B`. -/
@[expose, instance_reducible]
def instNeg : Neg (DiscretePresheafSection P B) where
  neg s :=
    { app := fun U p ↦ -s.app U p
      naturality := fun f p ↦ by rw [map_neg, s.naturality f p] }

attribute [local instance] instZero instAdd instNeg

/-- Pointwise abelian group structure on `DiscretePresheafSection P B`. -/
@[expose, instance_reducible]
def instAddCommGroup : AddCommGroup (DiscretePresheafSection P B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext U p; exact add_assoc _ _ _
  zero_add _ := by ext U p; exact zero_add _
  add_zero _ := by ext U p; exact add_zero _
  neg_add_cancel _ := by ext U p; exact neg_add_cancel _
  add_comm _ _ := by ext U p; exact add_comm _ _

attribute [local instance] instAddCommGroup

@[simp] theorem add_app (s t : DiscretePresheafSection P B) (U : Cᵒᵖ) (p : P.obj U) :
    (s + t).app U p = s.app U p + t.app U p := rfl

@[simp] theorem zero_app (U : Cᵒᵖ) (p : P.obj U) :
    (0 : DiscretePresheafSection P B).app U p = 0 := rfl

@[simp] theorem neg_app (s : DiscretePresheafSection P B) (U : Cᵒᵖ) (p : P.obj U) :
    (-s).app U p = -s.app U p := rfl

end DiscretePresheafSection

attribute [local instance] DiscretePresheafSection.instAddCommGroup

/-- The abelian group `Γ_P B = Nat(P, forget B)` in `AddCommGrpCat.{v}`. -/
abbrev discretePresheafSectionsObj (P : Cᵒᵖ ⥤ Type v) (B : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    AddCommGrpCat.{v} :=
  AddCommGrpCat.of (DiscretePresheafSection P B)

/-- The functor `Γ_P : (Cᵒᵖ ⥤ AddCommGrpCat) ⥤ AddCommGrpCat` sending an abelian presheaf `B`
to `Nat(P, forget B)` with pointwise addition (`#3920#issuecomment-8021472441` §1). -/
@[expose]
def discretePresheafSectionsFunctor (P : Cᵒᵖ ⥤ Type v) :
    (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{v} where
  obj B := discretePresheafSectionsObj P B
  map {B₁ B₂} φ := AddCommGrpCat.ofHom
    { toFun := fun s ↦
        { app := fun U p ↦ φ.app U (s.app U p)
          naturality := fun {U V} f p ↦ by
            have hnat := ConcreteCategory.congr_hom (φ.naturality f) (s.app U p)
            dsimp at hnat
            rw [← hnat, s.naturality f p] }
      map_zero' := by ext U p; exact map_zero (φ.app U).hom
      map_add' := fun s t ↦ by ext U p; exact map_add (φ.app U).hom (s.app U p) (t.app U p) }
  map_id B := by ext s U p; rfl
  map_comp φ ψ := by ext s U p; rfl

/-- `Γ_P` is an additive functor for every discrete presheaf `P`. -/
theorem discretePresheafSectionsFunctor_additive (P : Cᵒᵖ ⥤ Type v) :
    (discretePresheafSectionsFunctor P).Additive where
  map_add {B₁ B₂} φ ψ := by
    ext s
    apply DiscretePresheafSection.ext
    funext U p
    rfl

/-- Functoriality of `Γ_P B` contravariantly in the discrete presheaf `P`. -/
@[expose]
def discretePresheafSectionsPrecomp {P Q : Cᵒᵖ ⥤ Type v} (α : P ⟶ Q)
    (B : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    discretePresheafSectionsObj Q B ⟶ discretePresheafSectionsObj P B :=
  AddCommGrpCat.ofHom
    { toFun := fun s ↦
        { app := fun U p ↦ s.app U (α.app U p)
          naturality := fun {U V} f p ↦ by
            rw [s.naturality f (α.app U p)]
            have hnat := ConcreteCategory.congr_hom (α.naturality f) p
            dsimp at hnat
            rw [hnat] }
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- For a representable presheaf `P = yoneda.obj U`, `Γ_{yU} B ≅ B(U)`. -/
def discretePresheafSectionsYonedaIso (U : C) (B : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    discretePresheafSectionsObj (yoneda.obj U) B ≅ B.obj (op U) :=
  AddEquiv.toAddCommGrpIso
    { toFun := fun (s : DiscretePresheafSection (yoneda.obj U) B) ↦ s.app (op U) (𝟙 U)
      invFun := fun x ↦
        { app := fun V f ↦ B.map f.op x
          naturality := fun {V W} g f ↦ by
            change B.map g (B.map f.op x) = B.map (g.unop ≫ f).op x
            rw [op_comp, Functor.map_comp]
            rfl }
      left_inv := fun s ↦ by
        apply DiscretePresheafSection.ext
        funext V f
        change B.map f.op (s.app (op U) (𝟙 U)) = s.app V f
        rw [s.naturality f.op (𝟙 U)]
        dsimp [yoneda]
        rw [Category.comp_id]
      right_inv := fun x ↦ by
        change B.map (𝟙 (op U)) x = x
        simp
      map_add' := fun _ _ ↦ rfl }

/-- **Sheaf descent on covering sieves (`#3920#issuecomment-8021472441` §2).**
For any covering sieve `S ∈ J U` and any abelian sheaf `B : Sheaf J AddCommGrpCat`, the
restriction map `Γ_{yU} B ⟶ Γ_S B` is an isomorphism. -/
theorem isIso_discretePresheafSectionsPrecomp_of_mem_sieves (J : GrothendieckTopology C)
    {U : C} {S : Sieve U} (hS : S ∈ J U) (B : Sheaf J AddCommGrpCat.{v}) :
    IsIso (discretePresheafSectionsPrecomp (Sieve.functorInclusion S) B.obj) := by
  let hsf : Presieve.IsSheafFor (B.obj ⋙ forget AddCommGrpCat.{v}) (S : Presieve U) :=
    ((isSheaf_iff_isSheaf_of_type (J := J) (B.obj ⋙ forget AddCommGrpCat.{v})).1
      ((Presheaf.isSheaf_iff_isSheaf_forget J B.obj (forget AddCommGrpCat.{v})).1 B.property))
      S hS
  let e : DiscretePresheafSection S.functor B.obj ≃+ B.obj.obj (op U) :=
    { toFun := fun s ↦
        hsf.amalgamate (fun V f hf ↦ s.app (op V) ⟨f, hf⟩)
          (fun V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm ↦ by
            have h1 := s.naturality g₁.op ⟨f₁, hf₁⟩
            have h2 := s.naturality g₂.op ⟨f₂, hf₂⟩
            change B.obj.map g₁.op (s.app (op V₁) ⟨f₁, hf₁⟩) =
              B.obj.map g₂.op (s.app (op V₂) ⟨f₂, hf₂⟩)
            rw [h1, h2]
            congr 1
            exact Subtype.ext hcomm)
      invFun := fun x ↦
        { app := fun V f ↦ B.obj.map f.1.op x
          naturality := fun {V W} g f ↦ by
            change B.obj.map g (B.obj.map f.1.op x) = B.obj.map (g.unop ≫ f.1).op x
            rw [op_comp, Functor.map_comp]
            rfl }
      left_inv := fun s ↦ by
        apply DiscretePresheafSection.ext
        funext V ⟨f, hf⟩
        exact hsf.valid_glue _ f hf
      right_inv := fun x ↦ by
        symm
        exact hsf.isSeparatedFor.ext fun V f hf ↦
          (hsf.valid_glue (x := fun W g _ ↦ B.obj.map g.op x)
            (fun V₁ V₂ W g₁ g₂ f₁ f₂ _ _ hcomm ↦ by
              change B.obj.map g₁.op (B.obj.map f₁.op x) = B.obj.map g₂.op (B.obj.map f₂.op x)
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hcomm])
            f hf).symm
      map_add' := fun s t ↦ by
        symm
        exact hsf.isSeparatedFor.ext fun V f hf ↦ by
          change B.obj.map f.op (hsf.amalgamate (fun W g hg ↦ s.app (op W) ⟨g, hg⟩) _ +
              hsf.amalgamate (fun W g hg ↦ t.app (op W) ⟨g, hg⟩) _) =
            B.obj.map f.op (hsf.amalgamate (fun W g hg ↦ (s + t).app (op W) ⟨g, hg⟩) _)
          rw [map_add]
          have hs' := hsf.valid_glue
            (x := fun W g hg ↦ s.app (op W) ⟨g, hg⟩) (by
              intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
              have h1 := s.naturality g₁.op ⟨f₁, hf₁⟩
              have h2 := s.naturality g₂.op ⟨f₂, hf₂⟩
              change B.obj.map g₁.op (s.app (op V₁) ⟨f₁, hf₁⟩) =
                B.obj.map g₂.op (s.app (op V₂) ⟨f₂, hf₂⟩)
              rw [h1, h2]; congr 1; exact Subtype.ext hcomm) f hf
          have ht' := hsf.valid_glue
            (x := fun W g hg ↦ t.app (op W) ⟨g, hg⟩) (by
              intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
              have h1 := t.naturality g₁.op ⟨f₁, hf₁⟩
              have h2 := t.naturality g₂.op ⟨f₂, hf₂⟩
              change B.obj.map g₁.op (t.app (op V₁) ⟨f₁, hf₁⟩) =
                B.obj.map g₂.op (t.app (op V₂) ⟨f₂, hf₂⟩)
              rw [h1, h2]; congr 1; exact Subtype.ext hcomm) f hf
          have hst' := hsf.valid_glue
            (x := fun W g hg ↦ (s + t).app (op W) ⟨g, hg⟩) (by
              intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
              have h1 := (s + t).naturality g₁.op ⟨f₁, hf₁⟩
              have h2 := (s + t).naturality g₂.op ⟨f₂, hf₂⟩
              change B.obj.map g₁.op ((s + t).app (op V₁) ⟨f₁, hf₁⟩) =
                B.obj.map g₂.op ((s + t).app (op V₂) ⟨f₂, hf₂⟩)
              rw [h1, h2]; congr 1; exact Subtype.ext hcomm) f hf
          exact (congrArg₂ (· + ·) hs' ht').trans hst'.symm }
  have hcomp : discretePresheafSectionsPrecomp (Sieve.functorInclusion S) B.obj ≫
      e.toAddCommGrpIso.hom = (discretePresheafSectionsYonedaIso U B.obj).hom := by
    ext s
    exact hsf.isSeparatedFor.ext fun V f hf ↦ by
      have h1 := hsf.valid_glue (x := fun W g _ ↦ s.app (op W) g)
        (fun V₁ V₂ W g₁ g₂ f₁ f₂ _ _ hcomm ↦ by
          have h1 := s.naturality g₁.op f₁
          have h2 := s.naturality g₂.op f₂
          change B.obj.map g₁.op (s.app (op V₁) f₁) = B.obj.map g₂.op (s.app (op V₂) f₂)
          rw [h1, h2]
          exact congrArg (s.app (op W)) hcomm) f hf
      refine h1.trans ?_
      change s.app (op V) f = B.obj.map f.op (s.app (op U) (𝟙 U))
      rw [s.naturality f.op (𝟙 U)]
      dsimp [yoneda]
      rw [Category.comp_id]
  have hfac : discretePresheafSectionsPrecomp (Sieve.functorInclusion S) B.obj =
      (discretePresheafSectionsYonedaIso U B.obj).hom ≫ e.toAddCommGrpIso.inv := by
    rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfac]
  infer_instance

/-- The terminal discrete presheaf `1 : Cᵒᵖ ⥤ Type v`. -/
abbrev terminalPresheaf (C : Type v) [SmallCategory.{v} C] : Cᵒᵖ ⥤ Type v :=
  (Functor.const Cᵒᵖ).obj PUnit.{v + 1}

/-- The genuine arbitrary-site global sections functor `Γ_1 : Sheaf J AddCommGrpCat ⥤ AddCommGrpCat`
defined as `Nat(1, forget (i B))`, requiring **no** terminal object in `C`
(`#3920#issuecomment-8021472441` §4). -/
@[expose]
def arbitrarySiteGlobalSectionsFunctor (J : GrothendieckTopology C) :
    Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} :=
  sheafToPresheaf J AddCommGrpCat.{v} ⋙ discretePresheafSectionsFunctor (terminalPresheaf C)

/-- `arbitrarySiteGlobalSectionsFunctor J` is additive. -/
theorem arbitrarySiteGlobalSectionsFunctor_additive (J : GrothendieckTopology C) :
    (arbitrarySiteGlobalSectionsFunctor J).Additive := by
  let _ := discretePresheafSectionsFunctor_additive (terminalPresheaf C)
  dsimp [arbitrarySiteGlobalSectionsFunctor]
  infer_instance

/-- Helper: turn a global compatible section `s : DiscretePresheafSection (terminalPresheaf C) F`
into a morphism `(Functor.const Cᵒᵖ).obj (ULift ℤ) ⟶ F`. -/
private def sectionToConstZ {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (s : DiscretePresheafSection (terminalPresheaf C) F) :
    (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶ F where
  app U := AddCommGrpCat.ofHom
    { toFun := fun n ↦ n.down • s.app U PUnit.unit
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_zsmul] }
  naturality U V f := by
    ext ⟨n⟩
    change n • s.app V PUnit.unit = F.map f (n • s.app U PUnit.unit)
    rw [map_zsmul, s.naturality f PUnit.unit]
    rfl

private theorem sectionToConstZ_add {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (s t : DiscretePresheafSection (terminalPresheaf C) F) :
    sectionToConstZ (s + t) = sectionToConstZ s + sectionToConstZ t := by
  ext U ⟨n⟩
  change n • (s.app U PUnit.unit + t.app U PUnit.unit) =
    n • s.app U PUnit.unit + n • t.app U PUnit.unit
  exact smul_add n _ _

private theorem ulift_zsmul_one (n : ℤ) :
    n • (ULift.up (1 : ℤ) : ULift.{v} ℤ) = ULift.up n := by
  apply ULift.ext
  change n • (1 : ℤ) = n
  simp

private theorem sheaf_ΓHomEquiv_add (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] {X : AddCommGrpCat.{v}} {F : Sheaf J AddCommGrpCat.{v}}
    (φ ψ : (Functor.const Cᵒᵖ).obj X ⟶ F.obj) :
    Sheaf.ΓHomEquiv (φ + ψ) = Sheaf.ΓHomEquiv φ + Sheaf.ΓHomEquiv ψ := by
  let e :=
    ((sheafificationAdjunction J AddCommGrpCat.{v}).homAddEquiv ((Functor.const Cᵒᵖ).obj X) F).symm.trans
      ((constantSheafΓAdj J AddCommGrpCat.{v}).homAddEquiv X F)
  exact e.map_add φ ψ

/-- Canonical natural isomorphism between `arbitrarySiteGlobalSectionsFunctor J` (`Γ_1`) and
Mathlib's `Sheaf.Γ J AddCommGrpCat` on any small site `(C, J)` (no terminal object needed). -/
def arbitrarySiteGlobalSectionsIsoSheafGamma (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] :
    arbitrarySiteGlobalSectionsFunctor J ≅ Sheaf.Γ J AddCommGrpCat.{v} :=
  NatIso.ofComponents
    (fun F ↦ AddEquiv.toAddCommGrpIso <|
      { toFun := fun (s : DiscretePresheafSection (terminalPresheaf C) F.obj) ↦
          (Sheaf.ΓHomEquiv (sectionToConstZ s)) (ULift.up (1 : ℤ))
        invFun := fun x ↦
          let φ : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶ F.obj :=
            Sheaf.ΓHomEquiv.symm (AddCommGrpCat.ofHom
              { toFun := fun n ↦ n.down • x
                map_zero' := by simp
                map_add' := fun a b ↦ by simp [add_zsmul] })
          { app := fun U _ ↦ φ.app U (ULift.up (1 : ℤ))
            naturality := fun {U V} f _ ↦ by
              have hnat := ConcreteCategory.congr_hom (φ.naturality f) (ULift.up (1 : ℤ))
              exact hnat.symm }
        left_inv := fun (s : DiscretePresheafSection (terminalPresheaf C) F.obj) ↦ by
          apply DiscretePresheafSection.ext
          funext U u
          cases u
          let ψ : AddCommGrpCat.of (ULift.{v} ℤ) ⟶ (Sheaf.Γ J AddCommGrpCat.{v}).obj F :=
            Sheaf.ΓHomEquiv (sectionToConstZ s)
          let ψ' : AddCommGrpCat.of (ULift.{v} ℤ) ⟶ (Sheaf.Γ J AddCommGrpCat.{v}).obj F :=
            AddCommGrpCat.ofHom
              { toFun := fun n : ULift.{v} ℤ ↦ n.down • ψ (ULift.up (1 : ℤ))
                map_zero' := by simp
                map_add' := fun a b ↦ by simp [add_zsmul] }
          have hψ : ψ' = ψ := by
            ext ⟨n⟩
            change n • ψ (ULift.up (1 : ℤ)) = ψ (ULift.up n)
            rw [← map_zsmul ψ.hom, ulift_zsmul_one]
          change ((Sheaf.ΓHomEquiv.symm ψ').app U) (ULift.up (1 : ℤ)) = s.app U PUnit.unit
          rw [hψ, Equiv.symm_apply_apply]
          change (1 : ℤ) • s.app U PUnit.unit = s.app U PUnit.unit
          exact one_zsmul _
        right_inv := fun x ↦ by
          let α : AddCommGrpCat.of (ULift.{v} ℤ) ⟶ (Sheaf.Γ J AddCommGrpCat.{v}).obj F :=
            AddCommGrpCat.ofHom
              { toFun := fun n ↦ n.down • x
                map_zero' := by simp
                map_add' := fun a b ↦ by simp [add_zsmul] }
          let φ := Sheaf.ΓHomEquiv.symm α
          let s₀ : DiscretePresheafSection (terminalPresheaf C) F.obj :=
            { app := fun U _ ↦ φ.app U (ULift.up (1 : ℤ))
              naturality := fun {U V} f _ ↦ by
                have hnat := ConcreteCategory.congr_hom (φ.naturality f) (ULift.up (1 : ℤ))
                exact hnat.symm }
          have hφ : sectionToConstZ s₀ = φ := by
            ext U ⟨n⟩
            change n • φ.app U (ULift.up 1) = φ.app U (ULift.up n)
            rw [← map_zsmul (φ.app U).hom, ulift_zsmul_one]
          change (Sheaf.ΓHomEquiv (sectionToConstZ s₀)) (ULift.up 1) = x
          rw [hφ, Equiv.apply_symm_apply]
          change (1 : ℤ) • x = x
          exact one_zsmul _
        map_add' := fun (s t : DiscretePresheafSection (terminalPresheaf C) F.obj) ↦ by
          change (Sheaf.ΓHomEquiv (sectionToConstZ (s + t))) (ULift.up 1) =
            (Sheaf.ΓHomEquiv (sectionToConstZ s)) (ULift.up 1) +
              (Sheaf.ΓHomEquiv (sectionToConstZ t)) (ULift.up 1)
          rw [sectionToConstZ_add, sheaf_ΓHomEquiv_add]
          rfl })
    (fun {F G} f ↦ by
      ext (s : DiscretePresheafSection (terminalPresheaf C) F.obj)
      have hfφ : sectionToConstZ
          (((arbitrarySiteGlobalSectionsFunctor J).map f) s) =
          sectionToConstZ s ≫ f.hom := by
        ext U ⟨n⟩
        change n • f.hom.app U (s.app U PUnit.unit) = f.hom.app U (n • s.app U PUnit.unit)
        exact (map_zsmul (f.hom.app U).hom n _).symm
      change (Sheaf.ΓHomEquiv (sectionToConstZ (((arbitrarySiteGlobalSectionsFunctor J).map f) s)))
          (ULift.up 1) =
        ((Sheaf.Γ J AddCommGrpCat.{v}).map f) ((Sheaf.ΓHomEquiv (sectionToConstZ s)) (ULift.up 1))
      rw [hfφ, Sheaf.ΓHomEquiv_naturality_right]
      rfl)

/-- **Arbitrary-site degree-0 cohomology identification (`#3920#issuecomment-8021472441` §4).**
For **any** small site `(C, J)` (with no terminal object hypothesis), `Sheaf.functorH J 0` is
naturally isomorphic to `Sheaf.Γ J AddCommGrpCat`. -/
def sheafCohomologyZeroIsoSheafGamma (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] :
    (sheafCohomologyDeltaFunctor J).obj 0 ≅ Sheaf.Γ J AddCommGrpCat.{v} :=
  NatIso.ofComponents
    (fun F ↦ AddEquiv.toAddCommGrpIso <|
      Abelian.Ext.addEquiv₀.trans <|
        ((constantSheafΓAdj J AddCommGrpCat.{v}).homAddEquiv _ F).trans
          (AddCommGrpCat.uliftZMultiplesAddEquiv _))
    (fun {F G} f ↦ by
      ext (x : F.H 0)
      have hx : Abelian.Ext.addEquiv₀ (Sheaf.H.map f 0 x) = Abelian.Ext.addEquiv₀ x ≫ f :=
        Sheaf.H.addEquiv₀_map f x
      change ((((constantSheafΓAdj J AddCommGrpCat.{v}).homEquiv _ _)
          (Abelian.Ext.addEquiv₀ (Sheaf.H.map f 0 x))) (ULift.up (1 : ℤ))) =
        ((Sheaf.Γ J AddCommGrpCat.{v}).map f)
          ((((constantSheafΓAdj J AddCommGrpCat.{v}).homEquiv _ _)
            (Abelian.Ext.addEquiv₀ x)) (ULift.up (1 : ℤ)))
      rw [hx, Adjunction.homEquiv_naturality_right]
      rfl)

/-- Canonical natural isomorphism `Sheaf.functorH J 0 ≅ Γ_1` on any small site `(C, J)`. -/
def sheafCohomologyZeroIsoArbitraryGlobalSections (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] :
    (sheafCohomologyDeltaFunctor J).obj 0 ≅ arbitrarySiteGlobalSectionsFunctor J :=
  sheafCohomologyZeroIsoSheafGamma J ≪≫ (arbitrarySiteGlobalSectionsIsoSheafGamma J).symm

/-- **Arbitrary-site `rightDerived` comparison.** On any small site `(C, J)` (no terminal object
needed), `Sheaf.functorH J n` is naturally isomorphic to `(Γ_1).rightDerived n`. -/
def sheafCohomologyIsoRightDerived_arbitrarySite (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] (n : ℕ) :
    letI := arbitrarySiteGlobalSectionsFunctor_additive J
    Sheaf.functorH J n ≅ (arbitrarySiteGlobalSectionsFunctor J).rightDerived n := by
  letI := arbitrarySiteGlobalSectionsFunctor_additive J
  exact (sheafCohomologyDeltaFunctor J).isoRightDerivedOfIsoZero
    (sheafCohomologyDeltaFunctor_vanishesOnInjectives J)
    (arbitrarySiteGlobalSectionsFunctor J)
    (sheafCohomologyZeroIsoArbitraryGlobalSections J) n

/-- **Arbitrary-site truncated-resolution cokernel formula (HTT Remark 7.2.2.17 (3)).**
For any small site `(C, J)` (no terminal object needed), any abelian sheaf `A`, and any truncated
injective resolution `R : TruncatedInjectiveResolution A n`,
`Sheaf.H A (n + 1) ≅ cokernel (Γ_1(Iⁿ ⟶ J'))`. -/
def sheafCohomologyIsoCokernel_arbitrarySite (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] {A : Sheaf J AddCommGrpCat.{v}} {n : ℕ}
    (R : TruncatedInjectiveResolution A n) :
    AddCommGrpCat.of (Sheaf.H A (n + 1)) ≅
      cokernel ((arbitrarySiteGlobalSectionsFunctor J).map R.lastMap) :=
  (sheafCohomologyDeltaFunctor J).isoCokernelOfTruncatedResolution
    (sheafCohomologyDeltaFunctor_vanishesOnInjectives J) R ≪≫
    cokernel.mapIso _ _
      ((sheafCohomologyZeroIsoArbitraryGlobalSections J).app R.lastInjective)
      ((sheafCohomologyZeroIsoArbitraryGlobalSections J).app R.tailObj)
      ((sheafCohomologyZeroIsoArbitraryGlobalSections J).hom.naturality R.lastMap)

/-- **Arbitrary-site universal `δ`-functor comparison.** Any injective-vanishing `δ`-functor on
`Sheaf J AddCommGrpCat` extending `Γ_1` is uniquely isomorphic to `sheafCohomologyDeltaFunctor J`,
without assuming a terminal object in `C`. -/
def toposSheafCohomologyComparisonIso_arbitrarySite (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}]
    (H_topos : DeltaFunctor (Sheaf J AddCommGrpCat.{v}) AddCommGrpCat.{v})
    (hVanish : H_topos.VanishesOnInjectives)
    (e₀ : H_topos.obj 0 ≅ arbitrarySiteGlobalSectionsFunctor J) :
    DeltaFunctorIso H_topos (sheafCohomologyDeltaFunctor J) :=
  DeltaFunctor.uniqueIso_of_isUniversal
    (DeltaFunctor.isUniversal_of_vanishesOnInjectives hVanish)
    (sheafCohomologyDeltaFunctor_isUniversal J)
    (e₀ ≪≫ (sheafCohomologyZeroIsoArbitraryGlobalSections J).symm)

/-! #### Injective sheaves are injective presheaves, and coinduction splitting (`#3920#issuecomment-8021472441` §1) -/

/-- If `I` is an injective abelian sheaf on `(C, J)`, then its underlying presheaf `I.obj` is
injective in `Cᵒᵖ ⥤ AddCommGrpCat` (since `presheafToSheaf ⊣ sheafToPresheaf` and sheafification
is left exact, hence preserves monomorphisms). -/
theorem presheaf_injective_of_sheaf_injective (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] (I : Sheaf J AddCommGrpCat.{v}) [Injective I] :
    Injective I.obj :=
  (sheafificationAdjunction J AddCommGrpCat.{v}).map_injective I inferInstance

/-- The coinduced abelian presheaf `(R_v M)(W) = (v ⟶ W) → M` with restriction by precomposition
(`#3920#issuecomment-8021472441` §1). -/
@[expose, simps]
def coinducedPresheaf (v : C) (M : AddCommGrpCat.{v}) : Cᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj W := AddCommGrpCat.of ((v ⟶ W.unop) → M)
  map {W₁ W₂} g := AddCommGrpCat.ofHom
    { toFun := fun φ f ↦ φ (f ≫ g.unop)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  map_id W := by
    ext φ f
    change φ (f ≫ 𝟙 W.unop) = φ f
    rw [Category.comp_id]
  map_comp g₁ g₂ := by
    ext φ f
    change φ (f ≫ g₂.unop ≫ g₁.unop) = φ ((f ≫ g₂.unop) ≫ g₁.unop)
    rw [Category.assoc]

/-- The coinduction functor `R_v : AddCommGrpCat ⥤ (Cᵒᵖ ⥤ AddCommGrpCat)`. -/
@[expose, simps]
def coinducedPresheafFunctor (v : C) : AddCommGrpCat.{v} ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{v}) where
  obj M := coinducedPresheaf v M
  map {M₁ M₂} ψ :=
    { app := fun W ↦ AddCommGrpCat.ofHom
        { toFun := fun φ f ↦ ψ (φ f)
          map_zero' := by funext f; exact map_zero ψ.hom
          map_add' := fun φ₁ φ₂ ↦ by funext f; exact map_add ψ.hom (φ₁ f) (φ₂ f) }
      naturality := fun W₁ W₂ g ↦ by
        ext φ
        rfl }
  map_id M := by
    ext W φ
    rfl
  map_comp ψ₁ ψ₂ := by
    ext W φ
    rfl

/-- Evaluation at `op v` is left adjoint to the coinduction functor `R_v`. -/
def evalCoinducedAdj (v : C) :
    (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op v) ⊣ coinducedPresheafFunctor v :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B M ↦
        { toFun := fun α ↦
            { app := fun W ↦ AddCommGrpCat.ofHom
                { toFun := fun x (f : v ⟶ W.unop) ↦ α (B.map f.op x)
                  map_zero' := by funext f; simp
                  map_add' := fun x y ↦ by funext f; simp }
              naturality := fun W₁ W₂ g ↦ by
                ext x
                funext f
                change α (B.map f.op (B.map g x)) = α (B.map (f ≫ g.unop).op x)
                rw [op_comp, Functor.map_comp]
                rfl }
          invFun := fun β ↦ AddCommGrpCat.ofHom
            { toFun := fun x ↦ (β.app (op v) x) (𝟙 v)
              map_zero' := by
                have h0 : β.app (op v) 0 = 0 := map_zero (β.app (op v)).hom
                exact congrFun h0 (𝟙 v)
              map_add' := fun x y ↦ by
                have ha : β.app (op v) (x + y) = β.app (op v) x + β.app (op v) y :=
                  map_add (β.app (op v)).hom x y
                exact congrFun ha (𝟙 v) }
          left_inv := fun α ↦ by
            ext x
            change α (B.map (𝟙 (op v)) x) = α x
            simp
          right_inv := fun β ↦ by
            ext W x
            funext f
            change (β.app (op v) (B.map f.op x)) (𝟙 v) = (β.app W x) f
            have hnat := ConcreteCategory.congr_hom (β.naturality f.op) x
            have hnat' := congrFun hnat (𝟙 v)
            change (β.app (op v) (B.map f.op x)) (𝟙 v) = (β.app W x) (𝟙 v ≫ f) at hnat'
            rw [Category.id_comp] at hnat'
            exact hnat' }
      homEquiv_naturality_left_symm := fun {B₁ B₂ M} γ β ↦ by
        ext x
        rfl
      homEquiv_naturality_right := fun {B M₁ M₂} α ψ ↦ by
        ext W x
        rfl }

/-- Canonical presheaf morphism `B ⟶ ∏_{v : C} R_v(B(v))` sending `x ∈ B(W)` to
`(B(f)(x))_{v, f : v ⟶ W}` (`#3920#issuecomment-8021472441` §1). -/
def coinducedProductEmbedding (B : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    B ⟶ ∏ᶜ fun v : C ↦ coinducedPresheaf v (B.obj (op v)) :=
  Pi.lift fun v ↦ (evalCoinducedAdj v).unit.app B

/-- The canonical presheaf map `B ⟶ ∏_{v : C} R_v(B(v))` is a monomorphism (detected by the
`𝟙 W` component at `v = W`). -/
theorem mono_coinducedProductEmbedding (B : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    Mono (coinducedProductEmbedding B) := by
  have : ∀ W, Mono ((coinducedProductEmbedding B).app W) := fun W ↦ by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y hxy
    have hW : ((coinducedProductEmbedding B ≫ Pi.π (fun v : C ↦ coinducedPresheaf v (B.obj (op v)))
        W.unop).app W) x =
        ((coinducedProductEmbedding B ≫ Pi.π (fun v : C ↦ coinducedPresheaf v (B.obj (op v)))
        W.unop).app W) y := by
      simp only [NatTrans.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, hxy]
    have hlift : coinducedProductEmbedding B ≫
        Pi.π (fun v : C ↦ coinducedPresheaf v (B.obj (op v))) W.unop =
        (evalCoinducedAdj W.unop).unit.app B :=
      limit.lift_π (Fan.mk B fun v : C ↦ (evalCoinducedAdj v).unit.app B) ⟨W.unop⟩
    have hW' : (((evalCoinducedAdj W.unop).unit.app B).app W) x =
        (((evalCoinducedAdj W.unop).unit.app B).app W) y := by
      rw [← hlift]
      exact hW
    have hid := congrFun hW' (𝟙 W.unop)
    change B.map (𝟙 W) x = B.map (𝟙 W) y at hid
    simpa using hid
  exact NatTrans.mono_of_mono_app _

/-- **Coinduction splitting of injective abelian sheaves (`#3920#issuecomment-8021472441` §1).**
For any injective abelian sheaf `I` on `(C, J)`, the canonical embedding
`I.obj ⟶ ∏_{v : C} R_v(I(v))` is a split monomorphism in `Cᵒᵖ ⥤ AddCommGrpCat`. -/
def splitMono_coinducedProductEmbedding_of_injective (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] (I : Sheaf J AddCommGrpCat.{v}) [Injective I] :
    SplitMono (coinducedProductEmbedding I.obj) :=
  letI : Injective I.obj := presheaf_injective_of_sheaf_injective J I
  letI : Mono (coinducedProductEmbedding I.obj) := mono_coinducedProductEmbedding I.obj
  { retraction := Injective.factorThru (𝟙 I.obj) (coinducedProductEmbedding I.obj)
    id := Injective.comp_factorThru (𝟙 I.obj) (coinducedProductEmbedding I.obj) }

/-- Identification `Γ_P(R_v M) ≅ (P(v) → M)` for any discrete presheaf `P`, object `v : C`, and
abelian group `M` (`#3920#issuecomment-8021472441` §1). -/
def discretePresheafSectionsCoinducedIso (P : Cᵒᵖ ⥤ Type v) (v : C) (M : AddCommGrpCat.{v}) :
    discretePresheafSectionsObj P (coinducedPresheaf v M) ≅ AddCommGrpCat.of (P.obj (op v) → M) :=
  AddEquiv.toAddCommGrpIso
    { toFun := fun (s : DiscretePresheafSection P (coinducedPresheaf v M)) p ↦
        (s.app (op v) p) (𝟙 v)
      invFun := fun ψ ↦
        { app := fun W p (f : v ⟶ W.unop) ↦ ψ (P.map f.op p)
          naturality := fun {W₁ W₂} g p ↦ by
            funext f
            change ψ (P.map (f ≫ g.unop).op p) = ψ (P.map f.op (P.map g p))
            rw [op_comp, Functor.map_comp]
            rfl }
      left_inv := fun s ↦ by
        apply DiscretePresheafSection.ext
        funext W p f
        change (s.app (op v) (P.map f.op p)) (𝟙 v) = (s.app W p) f
        have hnat := s.naturality f.op p
        have hnat' := congrFun hnat (𝟙 v)
        change (s.app W p) (𝟙 v ≫ f) = (s.app (op v) (P.map f.op p)) (𝟙 v) at hnat'
        rw [Category.id_comp] at hnat'
        exact hnat'.symm
      right_inv := fun ψ ↦ by
        funext p
        change ψ (P.map (𝟙 (op v)) p) = ψ p
        simp
      map_add' := fun _ _ ↦ rfl }

end ArbitrarySiteGlobalSections

/-! ### Section 2: Moore normalization ↔ Book `SimplicialHomotopyGroup` & Dold–Kan homotopy groups -/

section MooreAndDoldKan

universe u

/-- Underlying simplicial set of a simplicial abelian group `G : SimplicialObject AddCommGrpCat`. -/
abbrev forgetSSet (G : SimplicialObject AddCommGrpCat.{u}) : SSet.{u} :=
  G ⋙ forget AddCommGrpCat.{u}

/-- The underlying simplicial set of any simplicial abelian group is a Kan complex
(via `SSet.kanComplex_of_map_add`). -/
theorem kanComplex_forgetSSet (G : SimplicialObject AddCommGrpCat.{u}) :
    (forgetSSet G).KanComplex :=
  SSet.kanComplex_of_map_add (X := forgetSSet G) fun f a b ↦ map_add (G.map f).hom a b

/-- Every degreewise surjective morphism of simplicial abelian groups forgets to a Kan fibration. -/
theorem fibration_forgetSSet_map_of_surjective {G H : SimplicialObject AddCommGrpCat.{u}}
    (p : G ⟶ H) (hp : ∀ n : ℕ, Function.Surjective (p.app (op ⦋n⦌))) :
    HomotopicalAlgebra.Fibration
      (Functor.whiskerRight p (forget AddCommGrpCat.{u}) : forgetSSet G ⟶ forgetSSet H) :=
  SSet.fibration_of_surjective_of_map_add
    (X := forgetSSet G) (Y := forgetSSet H)
    (fun f a b ↦ map_add (G.map f).hom a b)
    (Functor.whiskerRight p (forget AddCommGrpCat.{u}) : forgetSSet G ⟶ forgetSSet H)
    (fun n a b ↦ map_add (p.app n).hom a b)
    (fun ⟨⟨n⟩⟩ ↦ hp n)

/-- Normalized Moore subgroup `N_n(G) = ⋂_{i=1}^n ker(d_i)` of a simplicial abelian group `G`
(`#3920#issuecomment-8021472441` §3). -/
def mooreNormalized (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AddSubgroup (G _⦋n⦌) :=
  match n with
  | 0 => ⊤
  | n + 1 =>
    { carrier := { x : G _⦋n + 1⦌ | ∀ i : Fin (n + 1), G.δ i.succ x = 0 }
      zero_mem' := fun i ↦ map_zero (G.δ i.succ).hom
      add_mem' := fun hx hy i ↦ by rw [map_add, hx i, hy i, add_zero]
      neg_mem' := fun hx i ↦ by rw [map_neg, hx i, neg_zero] }

/-- Normalized Moore cycles `Z_n(N(G)) = ⋂_{i=0}^n ker(d_i)` (in degree `0`, all of `G_0`). -/
def mooreCycle (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AddSubgroup (G _⦋n⦌) :=
  match n with
  | 0 => ⊤
  | n + 1 =>
    { carrier := { x : G _⦋n + 1⦌ | ∀ i : Fin (n + 2), G.δ i x = 0 }
      zero_mem' := fun i ↦ map_zero (G.δ i).hom
      add_mem' := fun hx hy i ↦ by rw [map_add, hx i, hy i, add_zero]
      neg_mem' := fun hx i ↦ by rw [map_neg, hx i, neg_zero] }

/-- Normalized Moore boundaries `B_n(N(G)) = d_0(N_{n+1}(G))`. -/
def mooreBoundary (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AddSubgroup (G _⦋n⦌) where
  carrier := { x : G _⦋n⦌ | ∃ y ∈ mooreNormalized G (n + 1), G.δ (0 : Fin (n + 2)) y = x }
  zero_mem' := ⟨0, (mooreNormalized G (n + 1)).zero_mem, map_zero (G.δ (0 : Fin (n + 2))).hom⟩
  add_mem' := by
    rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
    exact ⟨y₁ + y₂, (mooreNormalized G (n + 1)).add_mem hy₁ hy₂, map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, (mooreNormalized G (n + 1)).neg_mem hy, map_neg _ _⟩

theorem mooreBoundary_le_mooreCycle (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    mooreBoundary G n ≤ mooreCycle G n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rintro _ ⟨y, hy, rfl⟩ i
    have hδ := ConcreteCategory.congr_hom (G.δ_comp_δ (Fin.zero_le i)) y
    change G.δ 0 (G.δ i.succ y) = G.δ i (G.δ (Fin.castSucc 0) y) at hδ
    rw [Fin.castSucc_zero] at hδ
    rw [← hδ, hy i, map_zero]

/-- The `n`-th Moore homology group `H_n(N(G)) = Z_n(N(G)) / B_n(N(G))` of a simplicial abelian
group `G`. -/
abbrev mooreHomology (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) : Type u :=
  mooreCycle G n ⧸ (mooreBoundary G n).comap (mooreCycle G n).subtype

/-- Helper: the constant `0` simplex `Δ[m] ⟶ forgetSSet G` corresponds under `yonedaEquiv` to
`0 : G _⦋m⦌`. -/
private theorem yonedaEquiv_const_zero (G : SimplicialObject AddCommGrpCat.{u}) (m : ℕ) :
    SSet.yonedaEquiv (SSet.const (0 : (forgetSSet G) _⦋0⦌) : (Δ[m] : SSet.{u}) ⟶ forgetSSet G) =
      (0 : G _⦋m⦌) := by
  have hfac : (SSet.const (0 : (forgetSSet G) _⦋0⦌) : (Δ[m] : SSet.{u}) ⟶ forgetSSet G) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) ≫
        (SSet.const (0 : (forgetSSet G) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ forgetSSet G) :=
    (SSet.comp_const _ _).symm
  rw [hfac, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_const]
  exact map_zero (G.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op).hom

/-- Bijection between pointed `n`-simplices `(forgetSSet G).PtSimplex n 0` and normalized Moore
cycles `mooreCycle G n` (`#3920#issuecomment-8021472441` §3). -/
def ptSimplexEquivMooreCycle (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    (forgetSSet G).PtSimplex n (0 : G _⦋0⦌) ≃ mooreCycle G n where
  toFun p :=
    match n with
    | 0 => ⟨SSet.yonedaEquiv p.map, trivial⟩
    | n + 1 =>
      ⟨SSet.yonedaEquiv p.map, fun i ↦ by
        have h := congrArg SSet.yonedaEquiv (p.δ_map i)
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
        exact h.trans (yonedaEquiv_const_zero G n)⟩
  invFun x :=
    match n with
    | 0 =>
      { map := SSet.yonedaEquiv.symm x.1
        comm := by ext }
    | n + 1 =>
      { map := SSet.yonedaEquiv.symm x.1
        comm := by
          refine SSet.boundary.hom_ext fun i ↦ ?_
          rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
            ← Category.assoc, SSet.comp_const, SSet.const_comp]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          exact (x.2 i).trans (yonedaEquiv_const_zero G n).symm }
  left_inv p := by
    cases n <;> (ext : 1; simp)
  right_inv x := by
    cases n <;> (apply Subtype.ext; simp)

private theorem ptSimplexEquivMooreCycle_val (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ)
    (p : (forgetSSet G).PtSimplex n (0 : G _⦋0⦌)) :
    (ptSimplexEquivMooreCycle G n p : G _⦋n⦌) = SSet.yonedaEquiv p.map := by
  cases n <;> rfl

private theorem ptSimplexEquivMooreCycle_symm_map (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ)
    (x : mooreCycle G n) :
    SSet.yonedaEquiv ((ptSimplexEquivMooreCycle G n).symm x).map = x.1 := by
  cases n <;> simp [ptSimplexEquivMooreCycle]

/-- Every face of a simplex whose `k`-th face is the only possibly nonzero face is a Moore cycle. -/
private theorem face_mem_mooreCycle_of_single_face {G : SimplicialObject AddCommGrpCat.{u}}
    {n : ℕ} (y : G _⦋n + 1⦌) (k : Fin (n + 2))
    (hy : ∀ j : Fin (n + 2), j ≠ k → G.δ j y = 0) :
    G.δ k y ∈ mooreCycle G n := by
  cases n with
  | zero => trivial
  | succ n =>
    intro i
    by_cases h : i.val < k.val
    · have hle : i ≤ k.pred (by intro hk; rw [hk] at h; exact Nat.not_lt_zero _ h) := by
        rw [Fin.le_iff_val_le_val, Fin.val_pred]
        omega
      have hδ := ConcreteCategory.congr_hom (G.δ_comp_δ hle) y
      change G.δ i (G.δ (k.pred _).succ y) = G.δ (k.pred _) (G.δ i.castSucc y) at hδ
      rw [Fin.succ_pred] at hδ
      rw [hδ, hy i.castSucc (by intro heq; apply ne_of_lt h; exact congrArg Fin.val heq), map_zero]
    · have hle : k.castLT (by
          have hk := k.isLt
          have hi := i.isLt
          omega) ≤ i := by
        rw [Fin.le_iff_val_le_val, Fin.val_castLT]
        omega
      have hδ := ConcreteCategory.congr_hom (G.δ_comp_δ hle) y
      change G.δ (k.castLT _) (G.δ i.succ y) = G.δ i (G.δ (k.castLT _).castSucc y) at hδ
      have hk' : (k.castLT (by have := k.isLt; have := i.isLt; omega)).castSucc = k := by
        ext; rfl
      rw [hk'] at hδ
      rw [← hδ, hy i.succ (by intro heq; have := congrArg Fin.val heq; simp at this; omega),
        map_zero]

/-- One step of sliding a single nonzero face downward from `k + 1` to `k` (`#3920#issuecomment-8021472441` §3). -/
private theorem single_face_slide_down {G : SimplicialObject AddCommGrpCat.{u}}
    {n : ℕ} (y : G _⦋n + 1⦌) (k : Fin (n + 1))
    (hy : ∀ j : Fin (n + 2), j ≠ k.succ → G.δ j y = 0) :
    let y' := y - G.σ k (G.δ k.succ y)
    (∀ j : Fin (n + 2), j ≠ k.castSucc → G.δ j y' = 0) ∧
      G.δ k.castSucc y' = -(G.δ k.succ y) := by
  have ha : G.δ k.succ y ∈ mooreCycle G n := face_mem_mooreCycle_of_single_face y k.succ hy
  have hface : ∀ j : Fin (n + 2),
      G.δ j (G.σ k (G.δ k.succ y)) =
        if j = k.castSucc ∨ j = k.succ then G.δ k.succ y else 0 := by
    intro j
    by_cases h1 : j = k.castSucc
    · subst h1
      simp only [true_or, ↓reduceIte]
      exact ConcreteCategory.congr_hom (G.δ_comp_σ_self (i := k)) _
    · by_cases h2 : j = k.succ
      · subst h2
        simp only [or_true, ↓reduceIte]
        exact ConcreteCategory.congr_hom (G.δ_comp_σ_succ (i := k)) _
      · simp only [h1, h2, or_self, ↓reduceIte]
        cases n with
        | zero =>
          fin_cases k; fin_cases j <;> contradiction
        | succ n =>
          by_cases hlt : j < k.castSucc
          · obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
            obtain ⟨k', rfl⟩ := k.eq_succ_of_ne_zero
              (Fin.ne_zero_of_lt (Fin.castSucc_lt_castSucc_iff.1 hlt))
            have hle : j' ≤ k'.castSucc := by
              rw [Fin.le_iff_val_le_val]
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt
              simp only [Fin.val_castSucc]
              omega
            have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_of_le hle) (G.δ k'.succ.succ y)
            change G.δ j'.castSucc (G.σ k'.succ (G.δ k'.succ.succ y)) =
              G.σ k' (G.δ j' (G.δ k'.succ.succ y)) at hσ
            rw [hσ, ha j', map_zero]
          · have hgt : k.succ < j := by
              rw [Fin.lt_def]
              have hne1 : j.val ≠ k.val := fun e ↦ h1 (Fin.ext e)
              have hne2 : j.val ≠ k.val + 1 := fun e ↦ h2 (Fin.ext e)
              simp only [Fin.lt_def, Fin.val_castSucc] at hlt
              simp only [Fin.val_succ]
              omega
            obtain ⟨j', rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hgt)
            obtain ⟨k', rfl⟩ := k.eq_castSucc_of_ne_last
              (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.1 hgt))
            have hgt' : k'.castSucc < j' := Fin.succ_lt_succ_iff.1 hgt
            have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_of_gt hgt') (G.δ k'.castSucc.succ y)
            change G.δ j'.succ (G.σ k'.castSucc (G.δ k'.castSucc.succ y)) =
              G.σ k' (G.δ j' (G.δ k'.castSucc.succ y)) at hσ
            rw [hσ, ha j', map_zero]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [map_sub, hface j]
    by_cases h2 : j = k.succ
    · subst h2
      simp
    · rw [hy j h2]
      simp [hj, h2]
  · rw [map_sub, hy k.castSucc (by intro h; have := congrArg Fin.val h; simp at this),
      hface k.castSucc]
    simp

/-- One step of sliding a single nonzero face upward from `k` to `k + 1` (the exact reverse of
`single_face_slide_down`). -/
private theorem single_face_slide_up {G : SimplicialObject AddCommGrpCat.{u}}
    {n : ℕ} (y : G _⦋n + 1⦌) (k : Fin (n + 1))
    (hy : ∀ j : Fin (n + 2), j ≠ k.castSucc → G.δ j y = 0) :
    let y' := G.σ k (G.δ k.castSucc y) - y
    (∀ j : Fin (n + 2), j ≠ k.succ → G.δ j y' = 0) ∧
      G.δ k.succ y' = G.δ k.castSucc y := by
  have ha : G.δ k.castSucc y ∈ mooreCycle G n := face_mem_mooreCycle_of_single_face y k.castSucc hy
  have hface : ∀ j : Fin (n + 2),
      G.δ j (G.σ k (G.δ k.castSucc y)) =
        if j = k.castSucc ∨ j = k.succ then G.δ k.castSucc y else 0 := by
    intro j
    by_cases h1 : j = k.castSucc
    · subst h1
      simp only [true_or, ↓reduceIte]
      exact ConcreteCategory.congr_hom (G.δ_comp_σ_self (i := k)) _
    · by_cases h2 : j = k.succ
      · subst h2
        simp only [or_true, ↓reduceIte]
        exact ConcreteCategory.congr_hom (G.δ_comp_σ_succ (i := k)) _
      · simp only [h1, h2, or_self, ↓reduceIte]
        cases n with
        | zero =>
          fin_cases k; fin_cases j <;> contradiction
        | succ n =>
          by_cases hlt : j < k.castSucc
          · obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
            obtain ⟨k', rfl⟩ := k.eq_succ_of_ne_zero
              (Fin.ne_zero_of_lt (Fin.castSucc_lt_castSucc_iff.1 hlt))
            have hle : j' ≤ k'.castSucc := by
              rw [Fin.le_iff_val_le_val]
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt
              simp only [Fin.val_castSucc]
              omega
            have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_of_le hle) (G.δ k'.succ.castSucc y)
            change G.δ j'.castSucc (G.σ k'.succ (G.δ k'.succ.castSucc y)) =
              G.σ k' (G.δ j' (G.δ k'.succ.castSucc y)) at hσ
            rw [hσ, ha j', map_zero]
          · have hgt : k.succ < j := by
              rw [Fin.lt_def]
              have hne1 : j.val ≠ k.val := fun e ↦ h1 (Fin.ext e)
              have hne2 : j.val ≠ k.val + 1 := fun e ↦ h2 (Fin.ext e)
              simp only [Fin.lt_def, Fin.val_castSucc] at hlt
              simp only [Fin.val_succ]
              omega
            obtain ⟨j', rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hgt)
            obtain ⟨k', rfl⟩ := k.eq_castSucc_of_ne_last
              (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.1 hgt))
            have hgt' : k'.castSucc < j' := Fin.succ_lt_succ_iff.1 hgt
            have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_of_gt hgt') (G.δ k'.castSucc.castSucc y)
            change G.δ j'.succ (G.σ k'.castSucc (G.δ k'.castSucc.castSucc y)) =
              G.σ k' (G.δ j' (G.δ k'.castSucc.castSucc y)) at hσ
            rw [hσ, ha j', map_zero]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [map_sub, hface j]
    by_cases h1 : j = k.castSucc
    · subst h1
      simp
    · rw [hy j h1]
      simp [h1, hj]
  · rw [map_sub, hy k.succ (by intro h; have := congrArg Fin.val h; simp at this),
      hface k.succ]
    simp

/-- Inductively slide a single nonzero face from index `k` down to index `0`, showing the face
lies in `mooreBoundary G n`. -/
private theorem mem_mooreBoundary_of_single_face {G : SimplicialObject AddCommGrpCat.{u}}
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (y : G _⦋n + 1⦌)
    (hy : ∀ j : Fin (n + 2), j ≠ ⟨k, by omega⟩ → G.δ j y = 0) :
    G.δ ⟨k, by omega⟩ y ∈ mooreBoundary G n := by
  induction k generalizing y with
  | zero => exact ⟨y, fun i ↦ hy i.succ (Fin.succ_ne_zero i), rfl⟩
  | succ k ih =>
    let kf : Fin (n + 1) := ⟨k, by omega⟩
    have hy' : ∀ j : Fin (n + 2), j ≠ kf.succ → G.δ j y = 0 := hy
    obtain ⟨hzero, hval⟩ := single_face_slide_down y kf hy'
    have hmem := ih (by omega) (y - G.σ kf (G.δ kf.succ y)) hzero
    have hneg : -(G.δ kf.succ y) ∈ mooreBoundary G n := by
      rwa [← hval]
    have hpos : G.δ kf.succ y ∈ mooreBoundary G n := by
      simpa using (mooreBoundary G n).neg_mem hneg
    exact hpos

/-- Inductively slide a normalized Moore boundary from face `0` up to face `k`. -/
private theorem exists_single_face_of_mem_mooreBoundary {G : SimplicialObject AddCommGrpCat.{u}}
    {n : ℕ} {a : G _⦋n⦌} (ha : a ∈ mooreBoundary G n) (k : ℕ) (hk : k ≤ n) :
    ∃ y : G _⦋n + 1⦌,
      (∀ j : Fin (n + 2), j ≠ ⟨k, by omega⟩ → G.δ j y = 0) ∧
        G.δ ⟨k, by omega⟩ y = a := by
  induction k with
  | zero =>
    obtain ⟨y, hy, rfl⟩ := ha
    exact ⟨y, fun j hj ↦ by
      obtain ⟨i, rfl⟩ := j.eq_succ_of_ne_zero (fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h)))
      exact hy i, rfl⟩
  | succ k ih =>
    obtain ⟨y, hy, hval⟩ := ih (by omega)
    let kf : Fin (n + 1) := ⟨k, by omega⟩
    obtain ⟨hzero, hval'⟩ := single_face_slide_up y kf hy
    exact ⟨G.σ kf (G.δ kf.castSucc y) - y, hzero, hval'.trans hval⟩

/-- **Exact homotopy-relation characterization (`#3920#issuecomment-8021472441` §3).**
For any simplicial abelian group `G` and pointed `n`-simplices `p, q : (forgetSSet G).PtSimplex n 0`,
`p` and `q` are related by the Book's `RelStruct` at `Fin.last n` if and only if
`yonedaEquiv p.map - yonedaEquiv q.map` is a normalized Moore boundary. -/
theorem relStruct_iff_sub_mem_mooreBoundary (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ)
    (p q : (forgetSSet G).PtSimplex n (0 : G _⦋0⦌)) :
    Nonempty (p.RelStruct q (Fin.last n)) ↔
      SSet.yonedaEquiv p.map - SSet.yonedaEquiv q.map ∈ mooreBoundary G n := by
  let b : G _⦋n⦌ := SSet.yonedaEquiv p.map
  let c : G _⦋n⦌ := SSet.yonedaEquiv q.map
  have hc : c ∈ mooreCycle G n := by
    change SSet.yonedaEquiv q.map ∈ mooreCycle G n
    rw [← ptSimplexEquivMooreCycle_val G n q]
    exact (ptSimplexEquivMooreCycle G n q).2
  have hσc : ∀ j : Fin (n + 2),
      G.δ j (G.σ (Fin.last n) c) =
        if j = (Fin.last n).castSucc ∨ j = (Fin.last n).succ then c else 0 := by
    intro j
    by_cases h1 : j = (Fin.last n).castSucc
    · subst h1; simp only [true_or, ↓reduceIte]
      exact ConcreteCategory.congr_hom (G.δ_comp_σ_self (i := Fin.last n)) c
    · by_cases h2 : j = (Fin.last n).succ
      · subst h2; simp only [or_true, ↓reduceIte]
        exact ConcreteCategory.congr_hom (G.δ_comp_σ_succ (i := Fin.last n)) c
      · simp only [h1, h2, or_self, ↓reduceIte]
        cases n with
        | zero => fin_cases j <;> contradiction
        | succ n =>
          have hlt : j < (Fin.last (n + 1)).castSucc := by
            rw [Fin.lt_def]
            have hne1 : j.val ≠ n + 1 := fun e ↦ h1 (Fin.ext (by simpa using e))
            have hne2 : j.val ≠ n + 2 := fun e ↦ h2 (Fin.ext (by simpa using e))
            have := j.isLt
            simp only [Fin.val_castSucc, Fin.val_last]
            omega
          obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
          have hle : j' ≤ (Fin.last n).castSucc := by
            rw [Fin.le_iff_val_le_val]
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hlt
            simp only [Fin.val_castSucc, Fin.val_last]
            omega
          have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_of_le hle) c
          change G.δ j'.castSucc (G.σ (Fin.last n).succ c) = G.σ (Fin.last n) (G.δ j' c) at hσ
          have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [hlast] at hσ
          rw [hσ, hc j', map_zero]
  constructor
  · rintro ⟨r⟩
    let w : G _⦋n + 1⦌ := SSet.yonedaEquiv r.map
    have hd_last : G.δ (Fin.last n).castSucc w = b := by
      have h := congrArg SSet.yonedaEquiv r.δ_castSucc_map
      rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    have hd_succ : G.δ (Fin.last n).succ w = c := by
      have h := congrArg SSet.yonedaEquiv r.δ_succ_map
      rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    have hd_lt : ∀ j : Fin (n + 2), j < (Fin.last n).castSucc → G.δ j w = 0 := by
      intro j hj
      have h := congrArg SSet.yonedaEquiv (r.δ_map_of_lt j hj)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
      exact h.trans (yonedaEquiv_const_zero G n)
    let u : G _⦋n + 1⦌ := w - G.σ (Fin.last n) c
    have hu_zero : ∀ j : Fin (n + 2), j ≠ ⟨n, by omega⟩ → G.δ j u = 0 := by
      intro j hj
      have hne1 : j ≠ (Fin.last n).castSucc := fun e ↦ hj (by simpa [Fin.ext_iff] using e)
      rw [map_sub, hσc j]
      by_cases h2 : j = (Fin.last n).succ
      · subst h2
        simp only [or_true, ↓reduceIte, hd_succ, sub_self]
      · have hlt : j < (Fin.last n).castSucc := by
          rw [Fin.lt_def]
          have := j.isLt
          have h1' : j.val ≠ n := fun e ↦ hne1 (Fin.ext (by simpa using e))
          have h2' : j.val ≠ n + 1 := fun e ↦ h2 (Fin.ext (by simpa using e))
          simp only [Fin.val_castSucc, Fin.val_last]
          omega
        simp only [hd_lt j hlt, hne1, h2, or_self, ↓reduceIte, sub_self]
    have hu_val : G.δ ⟨n, by omega⟩ u = b - c := by
      have heq : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by ext; simp
      rw [heq, map_sub, hd_last, hσc (Fin.last n).castSucc]
      simp only [true_or, ↓reduceIte]
    change b - c ∈ mooreBoundary G n
    rw [← hu_val]
    exact mem_mooreBoundary_of_single_face n le_rfl u hu_zero
  · intro hmem
    obtain ⟨u, hu_zero, hu_val⟩ := exists_single_face_of_mem_mooreBoundary hmem n le_rfl
    let w : G _⦋n + 1⦌ := u + G.σ (Fin.last n) c
    have heq : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by ext; simp
    refine ⟨{
      map := SSet.yonedaEquiv.symm w
      δ_castSucc_map := by
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change G.δ (Fin.last n).castSucc (u + G.σ (Fin.last n) c) = b
        rw [map_add, ← heq, hu_val, heq, hσc (Fin.last n).castSucc]
        simp only [true_or, ↓reduceIte]
        exact sub_add_cancel b c
      δ_succ_map := by
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change G.δ (Fin.last n).succ (u + G.σ (Fin.last n) c) = c
        rw [map_add, hu_zero (Fin.last n).succ (by intro h; have := congrArg Fin.val h; simp at this),
          hσc (Fin.last n).succ]
        simp only [or_true, ↓reduceIte, zero_add]
      δ_map_of_lt := fun j hj ↦ by
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have hne1 : j ≠ (Fin.last n).castSucc := ne_of_lt hj
        have hne2 : j ≠ (Fin.last n).succ := by
          intro h
          rw [Fin.lt_def, h] at hj
          simp at hj
        refine Eq.trans ?_ (yonedaEquiv_const_zero G n).symm
        change G.δ j (u + G.σ (Fin.last n) c) = 0
        rw [map_add, hu_zero j (by rw [heq]; exact hne1), hσc j]
        simp only [hne1, hne2, or_self, ↓reduceIte, add_zero]
      δ_map_of_gt := fun j hj ↦ by
        exfalso
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }⟩

/-- **Moore homology ↔ Book `SimplicialHomotopyGroup` bijection (`#3920#issuecomment-8021472441` §3).**
For every simplicial abelian group `G` and every degree `n : ℕ`,
`SimplicialHomotopyGroup (forgetSSet G) n 0 ≃ mooreHomology G n`. -/
def simplicialHomotopyGroupEquivMooreHomology (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    SimplicialHomotopyGroup (forgetSSet G) n (0 : G _⦋0⦌) ≃ mooreHomology G n where
  toFun := Quot.lift
    (fun p ↦ QuotientAddGroup.mk (ptSimplexEquivMooreCycle G n p))
    (fun p q h ↦ by
      rw [QuotientAddGroup.eq]
      change -(ptSimplexEquivMooreCycle G n p : G _⦋n⦌) +
        (ptSimplexEquivMooreCycle G n q : G _⦋n⦌) ∈ mooreBoundary G n
      rw [ptSimplexEquivMooreCycle_val, ptSimplexEquivMooreCycle_val]
      have hsub : SSet.yonedaEquiv p.map - SSet.yonedaEquiv q.map ∈ mooreBoundary G n :=
        (relStruct_iff_sub_mem_mooreBoundary G n p q).1 h
      have hneg := (mooreBoundary G n).neg_mem hsub
      have heq : -SSet.yonedaEquiv p.map + SSet.yonedaEquiv q.map =
          -(SSet.yonedaEquiv p.map - SSet.yonedaEquiv q.map) := by abel
      exact heq.symm ▸ hneg)
  invFun := Quotient.lift
    (fun x : mooreCycle G n ↦ SimplicialHomotopyGroup.mk ((ptSimplexEquivMooreCycle G n).symm x))
    (fun x y hxy ↦ by
      have hmem : -x.1 + y.1 ∈ mooreBoundary G n :=
        (QuotientAddGroup.leftRel_apply (s := (mooreBoundary G n).comap (mooreCycle G n).subtype)).1 hxy
      have hsub : x.1 - y.1 ∈ mooreBoundary G n := by
        have hneg := (mooreBoundary G n).neg_mem hmem
        have heq : x.1 - y.1 = -(-x.1 + y.1) := by abel
        rw [heq]
        exact hneg
      apply SimplicialHomotopyGroup.mk_eq_mk_of_relStruct
      refine ((relStruct_iff_sub_mem_mooreBoundary G n _ _).2 ?_).some
      rw [ptSimplexEquivMooreCycle_symm_map, ptSimplexEquivMooreCycle_symm_map]
      exact hsub)
  left_inv g := by
    induction g using SimplicialHomotopyGroup.induction_on with | h p =>
    change SimplicialHomotopyGroup.mk ((ptSimplexEquivMooreCycle G n).symm
      (ptSimplexEquivMooreCycle G n p)) = SimplicialHomotopyGroup.mk p
    rw [Equiv.symm_apply_apply]
  right_inv x := by
    induction x using QuotientAddGroup.induction_on with | H c =>
    change QuotientAddGroup.mk (ptSimplexEquivMooreCycle G n
      ((ptSimplexEquivMooreCycle G n).symm c)) = QuotientAddGroup.mk c
    rw [Equiv.apply_symm_apply]

/-- **Explicit `MulStruct` additivity witness (`#3920#issuecomment-8021472441` §3).**
For any two pointed `(n + 1)`-simplices `p, q` in `forgetSSet G`, the sum of degenerate
`(n + 2)`-simplices `s_n(q) + s_{n+1}(p)` is a literal `PtSimplex.MulStruct` witness for `p + q`! -/
theorem simplicialHomotopyGroup_mul_eq_add (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ)
    (p q : (forgetSSet G).PtSimplex (n + 1) (0 : G _⦋0⦌)) :
    letI : (forgetSSet G).KanComplex := kanComplex_forgetSSet G
    SimplicialHomotopyGroup.mk p * SimplicialHomotopyGroup.mk q =
      SimplicialHomotopyGroup.mk ((ptSimplexEquivMooreCycle G (n + 1)).symm
        (ptSimplexEquivMooreCycle G (n + 1) p + ptSimplexEquivMooreCycle G (n + 1) q)) := by
  let _ : (forgetSSet G).KanComplex := kanComplex_forgetSSet G
  let a : G _⦋n + 1⦌ := SSet.yonedaEquiv p.map
  let b : G _⦋n + 1⦌ := SSet.yonedaEquiv q.map
  have ha : a ∈ mooreCycle G (n + 1) := by
    change SSet.yonedaEquiv p.map ∈ mooreCycle G (n + 1)
    rw [← ptSimplexEquivMooreCycle_val G (n + 1) p]
    exact (ptSimplexEquivMooreCycle G (n + 1) p).2
  have hb : b ∈ mooreCycle G (n + 1) := by
    change SSet.yonedaEquiv q.map ∈ mooreCycle G (n + 1)
    rw [← ptSimplexEquivMooreCycle_val G (n + 1) q]
    exact (ptSimplexEquivMooreCycle G (n + 1) q).2
  let i₀ : Fin (n + 2) := (Fin.last n).castSucc
  let i₁ : Fin (n + 2) := Fin.last (n + 1)
  let w : G _⦋n + 2⦌ := G.σ i₀ b + G.σ i₁ a
  have hσ₀ : ∀ j : Fin (n + 3),
      G.δ j (G.σ i₀ b) = if j = i₀.castSucc ∨ j = i₀.succ then b else 0 := by
    intro j
    by_cases h1 : j = i₀.castSucc
    · subst h1; simp only [true_or, ↓reduceIte]
      exact ConcreteCategory.congr_hom (G.δ_comp_σ_self (i := i₀)) b
    · by_cases h2 : j = i₀.succ
      · subst h2; simp only [or_true, ↓reduceIte]
        exact ConcreteCategory.congr_hom (G.δ_comp_σ_succ (i := i₀)) b
      · simp only [h1, h2, or_self, ↓reduceIte]
        by_cases hlt : j < i₀.castSucc
        · obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
          obtain ⟨k', hk'⟩ := i₀.eq_succ_of_ne_zero
            (Fin.ne_zero_of_lt (Fin.castSucc_lt_castSucc_iff.1 hlt))
          have hle : j' ≤ k'.castSucc := by
            rw [Fin.le_iff_val_le_val]
            have hlt' : j'.val < i₀.val := hlt
            have hk'' : i₀.val = k'.val + 1 := congrArg Fin.val hk'
            simp only [Fin.val_castSucc]
            omega
          have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_of_le hle) b
          change G.δ j'.castSucc (G.σ k'.succ b) = G.σ k' (G.δ j' b) at hσ
          rw [← hk'] at hσ
          rw [hσ, hb j', map_zero]
        · have hgt : i₀.succ < j := by
            rw [Fin.lt_def]
            have hne1 : j.val ≠ i₀.val := fun e ↦ h1 (Fin.ext e)
            have hne2 : j.val ≠ i₀.val + 1 := fun e ↦ h2 (Fin.ext e)
            simp only [Fin.lt_def, Fin.val_castSucc] at hlt
            simp only [Fin.val_succ]
            omega
          obtain ⟨j', rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hgt)
          obtain ⟨k', hk'⟩ := i₀.eq_castSucc_of_ne_last
            (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.1 hgt))
          have hgt' : k'.castSucc < j' := by
            rw [hk']
            exact Fin.succ_lt_succ_iff.1 hgt
          have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_of_gt hgt') b
          change G.δ j'.succ (G.σ k'.castSucc b) = G.σ k' (G.δ j' b) at hσ
          rw [hk'] at hσ
          rw [hσ, hb j', map_zero]
  have hσ₁ : ∀ j : Fin (n + 3),
      G.δ j (G.σ i₁ a) = if j = i₁.castSucc ∨ j = i₁.succ then a else 0 := by
    intro j
    by_cases h1 : j = i₁.castSucc
    · subst h1; simp only [true_or, ↓reduceIte]
      exact ConcreteCategory.congr_hom (G.δ_comp_σ_self (i := i₁)) a
    · by_cases h2 : j = i₁.succ
      · subst h2; simp only [or_true, ↓reduceIte]
        exact ConcreteCategory.congr_hom (G.δ_comp_σ_succ (i := i₁)) a
      · simp only [h1, h2, or_self, ↓reduceIte]
        have hlt : j < i₁.castSucc := by
          rw [Fin.lt_def]
          have hne1 : j.val ≠ n + 1 := fun e ↦ h1 (Fin.ext (by simpa [i₁] using e))
          have hne2 : j.val ≠ n + 2 := fun e ↦ h2 (Fin.ext (by simpa [i₁] using e))
          have := j.isLt
          simp only [i₁, Fin.val_castSucc, Fin.val_last]
          omega
        obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
        have hle : j' ≤ (Fin.last n).castSucc := by
          rw [Fin.le_iff_val_le_val]
          simp only [i₁, Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hlt
          simp only [Fin.val_castSucc, Fin.val_last]
          omega
        have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_of_le hle) a
        change G.δ j'.castSucc (G.σ (Fin.last n).succ a) = G.σ (Fin.last n) (G.δ j' a) at hσ
        have hlast : (Fin.last n).succ = i₁ := by ext; simp [i₁]
        rw [hlast] at hσ
        rw [hσ, ha j', map_zero]
  have hmul : SSet.PtSimplex.MulStruct p q
      ((ptSimplexEquivMooreCycle G (n + 1)).symm
        (ptSimplexEquivMooreCycle G (n + 1) p + ptSimplexEquivMooreCycle G (n + 1) q))
      (Fin.last n) :=
    { map := SSet.yonedaEquiv.symm w
      δ_castSucc_castSucc_map := by
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change G.δ i₀.castSucc (G.σ i₀ b + G.σ i₁ a) = b
        rw [map_add, hσ₀, hσ₁]
        have h2 : i₀.castSucc ≠ i₁.castSucc := by
          intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
        have h3 : i₀.castSucc ≠ i₁.succ := by
          intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this; omega
        simp only [true_or, h2, h3, or_self, ↓reduceIte, add_zero]
      δ_succ_castSucc_map := by
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ptSimplexEquivMooreCycle_symm_map]
        change G.δ i₀.succ (G.σ i₀ b + G.σ i₁ a) =
          (ptSimplexEquivMooreCycle G (n + 1) p : G _⦋n + 1⦌) +
            (ptSimplexEquivMooreCycle G (n + 1) q : G _⦋n + 1⦌)
        rw [ptSimplexEquivMooreCycle_val, ptSimplexEquivMooreCycle_val, map_add, hσ₀, hσ₁]
        have h2 : i₀.succ = i₁.castSucc := by ext; simp [i₀, i₁]
        simp only [or_true, h2, true_or, ↓reduceIte]
        exact add_comm b a
      δ_succ_succ_map := by
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have h3 : (Fin.last n).succ.succ = i₁.succ := by ext; simp [i₁]
        change G.δ (Fin.last n).succ.succ (G.σ i₀ b + G.σ i₁ a) = a
        rw [h3, map_add, hσ₀, hσ₁]
        have h1 : i₁.succ ≠ i₀.castSucc := by
          intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this; omega
        have h2 : i₁.succ ≠ i₀.succ := by
          intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
        simp only [h1, h2, or_self, or_true, ↓reduceIte, zero_add]
      δ_map_of_lt := fun j hj ↦ by
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        refine Eq.trans ?_ (yonedaEquiv_const_zero G (n + 1)).symm
        change G.δ j (G.σ i₀ b + G.σ i₁ a) = 0
        rw [map_add, hσ₀, hσ₁]
        rw [Fin.lt_def] at hj
        simp only [Fin.val_castSucc, Fin.val_last] at hj
        have h1 : j ≠ i₀.castSucc := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
        have h2 : j ≠ i₀.succ := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
        have h3 : j ≠ i₁.castSucc := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
        have h4 : j ≠ i₁.succ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
        simp only [h1, h2, h3, h4, or_self, ↓reduceIte, add_zero]
      δ_map_of_gt := fun j hj ↦ by
        exfalso
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }
  exact SimplicialHomotopyGroup.mk_mul_mk_of_mulStruct hmul

/-- **Group isomorphism `π_{n+1}(forget G, 0) ≃* Multiplicative (H_{n+1}(N(G)))`**
(`#3920#issuecomment-8021472441` §3). -/
def simplicialHomotopyGroupMulEquivMooreHomology (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    letI : (forgetSSet G).KanComplex := kanComplex_forgetSSet G
    SimplicialHomotopyGroup (forgetSSet G) (n + 1) (0 : G _⦋0⦌) ≃*
      Multiplicative (mooreHomology G (n + 1)) :=
  letI : (forgetSSet G).KanComplex := kanComplex_forgetSSet G
  { (simplicialHomotopyGroupEquivMooreHomology G (n + 1)).trans Multiplicative.ofAdd with
    map_mul' := fun x y ↦ by
      induction x using SimplicialHomotopyGroup.induction_on with | h p =>
      induction y using SimplicialHomotopyGroup.induction_on with | h q =>
      rw [simplicialHomotopyGroup_mul_eq_add]
      change Multiplicative.ofAdd (QuotientAddGroup.mk
        (ptSimplexEquivMooreCycle G (n + 1) ((ptSimplexEquivMooreCycle G (n + 1)).symm
          (ptSimplexEquivMooreCycle G (n + 1) p + ptSimplexEquivMooreCycle G (n + 1) q)))) =
        Multiplicative.ofAdd (QuotientAddGroup.mk (ptSimplexEquivMooreCycle G (n + 1) p)) *
          Multiplicative.ofAdd (QuotientAddGroup.mk (ptSimplexEquivMooreCycle G (n + 1) q))
      rw [Equiv.apply_symm_apply]
      rfl }

/-- **Degree-0 path components `π₀(forget G) ≃ H₀(N(G))`** (`#3920#issuecomment-8021472441` §3). -/
def piZeroForgetSSetEquivMooreHomologyZero (G : SimplicialObject AddCommGrpCat.{u}) :
    SSet.π₀ (forgetSSet G) ≃ mooreHomology G 0 where
  toFun := SSet.π₀.lift
    (fun x : (forgetSSet G) _⦋0⦌ ↦ QuotientAddGroup.mk (⟨x, trivial⟩ : mooreCycle G 0))
    (fun a b e ↦ by
      let w : G _⦋1⦌ := e.edge
      have hd1 : G.δ (1 : Fin 2) w = a := e.src_eq
      have hd0 : G.δ (0 : Fin 2) w = b := e.tgt_eq
      let z : G _⦋1⦌ := w - G.σ (0 : Fin 1) a
      have hz : z ∈ mooreNormalized G 1 := fun i ↦ by
        fin_cases i
        change G.δ (1 : Fin 2) (w - G.σ (0 : Fin 1) a) = 0
        rw [map_sub, hd1]
        have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_succ (i := (0 : Fin 1))) a
        change G.δ (1 : Fin 2) (G.σ (0 : Fin 1) a) = a at hσ
        rw [hσ, sub_self]
      have hz0 : G.δ (0 : Fin 2) z = b - a := by
        rw [map_sub, hd0]
        have hσ := ConcreteCategory.congr_hom (G.δ_comp_σ_self (i := (0 : Fin 1))) a
        change G.δ (0 : Fin 2) (G.σ (0 : Fin 1) a) = a at hσ
        rw [hσ]
        rfl
      rw [QuotientAddGroup.eq]
      change -a + b ∈ mooreBoundary G 0
      have hmem : b - a ∈ mooreBoundary G 0 := ⟨z, hz, hz0⟩
      have heq : -a + b = b - a := by abel
      exact heq.symm ▸ hmem)
  invFun := Quotient.lift
    (fun x : mooreCycle G 0 ↦ SSet.π₀.mk (x.1 : (forgetSSet G) _⦋0⦌))
    (fun x y hxy ↦ by
      have hmem : -x.1 + y.1 ∈ mooreBoundary G 0 :=
        (QuotientAddGroup.leftRel_apply (s := (mooreBoundary G 0).comap (mooreCycle G 0).subtype)).1 hxy
      obtain ⟨z, hz, hz0⟩ := hmem
      let w : G _⦋1⦌ := z + G.σ (0 : Fin 1) x.1
      have hd1 : (forgetSSet G).δ (1 : Fin 2) w = x.1 := by
        change G.δ (1 : Fin 2) (z + G.σ (0 : Fin 1) x.1) = x.1
        have hz1 : G.δ (1 : Fin 2) z = 0 := hz 0
        rw [map_add, hz1, zero_add]
        exact ConcreteCategory.congr_hom (G.δ_comp_σ_succ (i := (0 : Fin 1))) x.1
      have hd0 : (forgetSSet G).δ (0 : Fin 2) w = y.1 := by
        change G.δ (0 : Fin 2) (z + G.σ (0 : Fin 1) x.1) = y.1
        rw [map_add, hz0]
        have hσ : G.δ (0 : Fin 2) (G.σ (0 : Fin 1) x.1) = x.1 :=
          ConcreteCategory.congr_hom (G.δ_comp_σ_self (i := (0 : Fin 1))) x.1
        rw [hσ]
        abel
      exact SSet.π₀.sound (SSet.Edge.mk w hd1 hd0))
  left_inv c := by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    rfl
  right_inv x := by
    induction x using QuotientAddGroup.induction_on with | H c =>
    rfl

/-- **Unified boundary-extension lemma for simplicial abelian groups.**
If `mooreHomology G k` is subsingleton (every Moore `k`-cycle is a Moore `k`-boundary), then every
sphere `∂Δ[k + 1] ⟶ forgetSSet G` extends to a `(k + 1)`-simplex `Δ[k + 1] ⟶ forgetSSet G`. -/
theorem exists_simplex_extension_forgetSSet_of_subsingleton_mooreHomology
    (G : SimplicialObject AddCommGrpCat.{u}) (k : ℕ)
    (hH : Subsingleton (mooreHomology G k))
    (g : (∂Δ[k + 1] : SSet.{u}) ⟶ forgetSSet G) :
    ∃ φ : (Δ[k + 1] : SSet.{u}) ⟶ forgetSSet G, (SSet.boundary (k + 1)).ι ≫ φ = g := by
  have : (forgetSSet G).KanComplex := kanComplex_forgetSSet G
  have hle : (Λ[k + 1, 0] : SSet.Subcomplex (Δ[k + 1] : SSet.{u})) ≤ SSet.boundary (k + 1) := by
    intro d s hs
    rw [SSet.mem_horn_iff_notMem_range] at hs
    rw [SSet.mem_boundary_iff_notMem_range]
    obtain ⟨j, -, hj⟩ := hs
    exact ⟨j, hj⟩
  let h0 : (Λ[k + 1, 0] : SSet.{u}) ⟶ forgetSSet G := Subcomplex.homOfLE hle ≫ g
  obtain ⟨w_hom, hw_hom⟩ := KanComplex.hornFilling (S := forgetSSet G) (n := k) (i := 0) h0
  let w : G _⦋k + 1⦌ := SSet.yonedaEquiv w_hom
  have hw_face : ∀ i : Fin (k + 1),
      G.δ i.succ w = (SSet.yonedaEquiv (SSet.boundary.ι i.succ ≫ g) : G _⦋k⦌) := by
    intro i
    have h1 : SSet.horn.ι 0 i.succ (Fin.succ_ne_zero i) ≫ h0 =
        SSet.boundary.ι i.succ ≫ g := by
      dsimp [h0]
      rw [← Category.assoc]
      congr 1
    have h2 : SSet.stdSimplex.δ i.succ ≫ w_hom = SSet.boundary.ι i.succ ≫ g := by
      rw [← SSet.horn.ι_ι 0 i.succ (Fin.succ_ne_zero i), Category.assoc, ← hw_hom, h1]
    have h3 := congrArg SSet.yonedaEquiv h2
    rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h3
  let g0 : G _⦋k⦌ := SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin (k + 2)) ≫ g)
  let x : G _⦋k⦌ := g0 - G.δ (0 : Fin (k + 2)) w
  have hx : x ∈ mooreCycle G k := by
    cases k with
    | zero => trivial
    | succ k =>
      intro j
      change G.δ j (g0 - G.δ (0 : Fin (k + 3)) w) = 0
      rw [map_sub]
      have hδw := ConcreteCategory.congr_hom (G.δ_comp_δ (Fin.zero_le j)) w
      change G.δ 0 (G.δ j.succ w) = G.δ j (G.δ (Fin.castSucc 0) w) at hδw
      rw [Fin.castSucc_zero] at hδw
      have hδg : G.δ j g0 =
          G.δ (0 : Fin (k + 2)) (SSet.yonedaEquiv (SSet.boundary.ι j.succ ≫ g) : G _⦋k + 1⦌) := by
        change (forgetSSet G).δ j (SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin (k + 3)) ≫ g)) =
          (forgetSSet G).δ (0 : Fin (k + 2)) (SSet.yonedaEquiv (SSet.boundary.ι j.succ ≫ g))
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
        congr 1
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        apply (cancel_mono (SSet.boundary (k + 2)).ι).1
        simp only [Category.assoc, SSet.boundary.ι_ι]
        exact (SSet.stdSimplex.δ_comp_δ (Fin.zero_le j)).symm
      rw [← hδw, hw_face j, hδg, sub_self]
  have hmem : x ∈ mooreBoundary G k := by
    have heq : (QuotientAddGroup.mk (⟨x, hx⟩ : mooreCycle G k) : mooreHomology G k) = 0 :=
      Subsingleton.elim _ _
    rw [QuotientAddGroup.eq_zero_iff] at heq
    exact heq
  obtain ⟨z, hz, hz0⟩ := hmem
  refine ⟨SSet.yonedaEquiv.symm (w + z), SSet.boundary.hom_ext fun j ↦ ?_⟩
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change G.δ j (w + z) = (SSet.yonedaEquiv (SSet.boundary.ι j ≫ g) : G _⦋k⦌)
  rw [map_add]
  by_cases hj : j = 0
  · subst hj
    rw [hz0]
    exact add_sub_cancel (G.δ (0 : Fin (k + 2)) w) g0
  · obtain ⟨i, rfl⟩ := j.eq_succ_of_ne_zero hj
    rw [hz i, add_zero, hw_face i]

set_option backward.isDefEq.respectTransparency false in
/-- Canonical isomorphism `AddCommGrpCat.of (mooreNormalized G n) ≅ N[G]_n` matching Mathlib's
`normalizedMooreComplex`. -/
def mooreNormalizedIso (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AddCommGrpCat.of (mooreNormalized G n) ≅
      ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).obj G).X n :=
  match n with
  | 0 =>
    { hom := AddCommGrpCat.ofHom (mooreNormalized G 0).subtype
      inv := AddCommGrpCat.ofHom
        { toFun := fun x ↦ ⟨x, trivial⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      hom_inv_id := by ext ⟨x, _⟩; rfl
      inv_hom_id := by ext x; rfl } ≪≫
      (asIso (⊤ : Subobject (G _⦋0⦌)).arrow).symm
  | n + 1 => by
    let S := AlgebraicTopology.NormalizedMooreComplex.objX G (n + 1)
    let ι : AddCommGrpCat.of (mooreNormalized G (n + 1)) ⟶ G _⦋n + 1⦌ :=
      AddCommGrpCat.ofHom (mooreNormalized G (n + 1)).subtype
    have hfac : Subobject.Factors S ι := by
      dsimp only [S]
      rw [AlgebraicTopology.NormalizedMooreComplex.objX_add_one, Subobject.finset_inf_factors]
      intro i _
      apply kernelSubobject_factors
      ext ⟨x, hx⟩
      exact hx i
    have hmem : ∀ x : (S : AddCommGrpCat.{u}), S.arrow x ∈ mooreNormalized G (n + 1) := by
      intro x i
      have hcomp := Subobject.factorThru_arrow _ _
        (Subobject.finset_inf_arrow_factors Finset.univ
          (fun k : Fin (n + 1) ↦ kernelSubobject (G.δ k.succ)) i (Finset.mem_univ i))
      have hzero : S.arrow ≫ G.δ i.succ = 0 := by
        change (Finset.univ.inf fun k : Fin (n + 1) ↦ kernelSubobject (G.δ k.succ)).arrow ≫
          G.δ i.succ = 0
        rw [← hcomp, Category.assoc, kernelSubobject_arrow_comp, comp_zero]
      exact ConcreteCategory.congr_hom hzero x
    let toS : AddCommGrpCat.of (mooreNormalized G (n + 1)) ⟶ (S : AddCommGrpCat.{u}) :=
      Subobject.factorThru S ι hfac
    let fromS : (S : AddCommGrpCat.{u}) ⟶ AddCommGrpCat.of (mooreNormalized G (n + 1)) :=
      AddCommGrpCat.ofHom
        { toFun := fun x ↦ ⟨S.arrow x, hmem x⟩
          map_zero' := Subtype.ext (map_zero S.arrow.hom)
          map_add' := fun x y ↦ Subtype.ext (map_add S.arrow.hom x y) }
    exact
      { hom := toS
        inv := fromS
        hom_inv_id := by
          ext ⟨x, hx⟩
          change (toS ≫ S.arrow) ⟨x, hx⟩ = x
          rw [Subobject.factorThru_arrow]
          rfl
        inv_hom_id := by
          change fromS ≫ toS = 𝟙 (S : AddCommGrpCat.{u})
          rw [← cancel_mono S.arrow, Category.assoc, Category.id_comp, Subobject.factorThru_arrow]
          ext x
          rfl }

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem mooreNormalizedIso_hom_arrow (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    (mooreNormalizedIso G n).hom ≫
        (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow =
      AddCommGrpCat.ofHom (mooreNormalized G n).subtype := by
  cases n with
  | zero =>
    change (AddCommGrpCat.ofHom (mooreNormalized G 0).subtype ≫
      inv (⊤ : Subobject (G _⦋0⦌)).arrow) ≫ (⊤ : Subobject (G _⦋0⦌)).arrow = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  | succ n =>
    dsimp only [mooreNormalizedIso]
    exact Subobject.factorThru_arrow _ _ _

/-- The explicit differential `d : N_{n+1}(G) ⟶ N_n(G)` given by `G.δ 0` agrees with Mathlib's
`normalizedMooreComplex` differential under `mooreNormalizedIso`. -/
def mooreNormalizedD (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AddCommGrpCat.of (mooreNormalized G (n + 1)) ⟶ AddCommGrpCat.of (mooreNormalized G n) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ ⟨G.δ (0 : Fin (n + 2)) x.1, by
        cases n with
        | zero => trivial
        | succ n =>
          intro i
          have hδ := ConcreteCategory.congr_hom (G.δ_comp_δ (Fin.zero_le i.succ)) x.1
          change G.δ 0 (G.δ i.succ.succ x.1) = G.δ i.succ (G.δ (Fin.castSucc 0) x.1) at hδ
          rw [Fin.castSucc_zero] at hδ
          rw [← hδ, x.2 i.succ, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (G.δ (0 : Fin (n + 2))).hom)
      map_add' := fun x y ↦ Subtype.ext (map_add (G.δ (0 : Fin (n + 2))).hom x.1 y.1) }

set_option backward.isDefEq.respectTransparency false in
theorem mooreNormalizedIso_d (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    mooreNormalizedD G n ≫ (mooreNormalizedIso G n).hom =
      (mooreNormalizedIso G (n + 1)).hom ≫
        ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).obj G).d (n + 1) n := by
  rw [← cancel_mono (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow,
    Category.assoc, Category.assoc, mooreNormalizedIso_hom_arrow]
  have hd : ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).obj G).d (n + 1) n =
      AlgebraicTopology.NormalizedMooreComplex.objD G n := by
    dsimp only [AlgebraicTopology.normalizedMooreComplex,
      AlgebraicTopology.NormalizedMooreComplex.obj]
    exact ChainComplex.of_d _ _ _
  rw [hd]
  cases n with
  | zero =>
    dsimp [AlgebraicTopology.NormalizedMooreComplex.objD]
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    change mooreNormalizedD G 0 ≫ AddCommGrpCat.ofHom (mooreNormalized G 0).subtype =
      (mooreNormalizedIso G 1).hom ≫
        (AlgebraicTopology.NormalizedMooreComplex.objX G 1).arrow ≫ G.δ (0 : Fin 2)
    rw [mooreNormalizedIso_hom_arrow_assoc]
    ext ⟨x, hx⟩
    rfl
  | succ n =>
    dsimp [AlgebraicTopology.NormalizedMooreComplex.objD]
    rw [Subobject.factorThru_arrow]
    change mooreNormalizedD G (n + 1) ≫ AddCommGrpCat.ofHom (mooreNormalized G (n + 1)).subtype =
      (mooreNormalizedIso G (n + 2)).hom ≫
        (AlgebraicTopology.NormalizedMooreComplex.objX G (n + 2)).arrow ≫ G.δ (0 : Fin (n + 3))
    rw [mooreNormalizedIso_hom_arrow_assoc]
    ext ⟨x, hx⟩
    rfl

/-- Inclusion `mooreCycle G n ⟶ mooreNormalized G n`. -/
private def mooreCycleToNormalized (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AddCommGrpCat.of (mooreCycle G n) ⟶ AddCommGrpCat.of (mooreNormalized G n) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ ⟨x.1, by
        cases n with
        | zero => trivial
        | succ n => intro i; exact x.2 i.succ⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Canonical isomorphism `AddCommGrpCat.of (mooreHomology G n) ≅ (N[G]).homology n` identifying
our explicit Moore homology group with Mathlib's `HomologicalComplex.homology` of the normalized
Moore complex. -/
def mooreHomologyIsoNormalizedHomology (G : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AddCommGrpCat.of (mooreHomology G n) ≅
      ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).obj G).homology n := by
  let N := (AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).obj G
  let toN : AddCommGrpCat.of (mooreCycle G n) ⟶ N.X n :=
    mooreCycleToNormalized G n ≫ (mooreNormalizedIso G n).hom
  have hcycles : IsLimit (KernelFork.ofι toN (by
      show toN ≫ N.d n (n - 1) = 0
      cases n with
      | zero =>
        rw [HomologicalComplex.shape _ 0 0 (by simp)]
        exact comp_zero
      | succ n =>
        change toN ≫ N.d (n + 1) n = 0
        rw [← cancel_mono (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow,
          Category.assoc, zero_comp]
        dsimp [toN]
        rw [Category.assoc, ← Category.assoc (mooreNormalizedIso G (n + 1)).hom,
          ← mooreNormalizedIso_d G n, Category.assoc, mooreNormalizedIso_hom_arrow]
        ext ⟨x, hx⟩
        exact hx 0)) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun {W} s hs ↦ AddCommGrpCat.ofHom
        { toFun := fun w ↦
            ⟨(AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow (s w), by
              cases n with
              | zero => trivial
              | succ n =>
                intro i
                by_cases hi : i = 0
                · subst hi
                  have hsw : N.d (n + 1) n (s w) = 0 := ConcreteCategory.congr_hom hs w
                  have hmor := congrArg
                    (· ≫ (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow)
                    (mooreNormalizedIso_d G n)
                  rw [Category.assoc, Category.assoc, mooreNormalizedIso_hom_arrow] at hmor
                  have hstep := ConcreteCategory.congr_hom hmor
                    ((mooreNormalizedIso G (n + 1)).inv (s w))
                  have hinv : (mooreNormalizedIso G (n + 1)).hom
                      ((mooreNormalizedIso G (n + 1)).inv (s w)) = s w :=
                    ConcreteCategory.congr_hom (mooreNormalizedIso G (n + 1)).inv_hom_id (s w)
                  change G.δ 0 (((mooreNormalizedIso G (n + 1)).inv (s w)).1) =
                    (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow
                      (N.d (n + 1) n ((mooreNormalizedIso G (n + 1)).hom
                        ((mooreNormalizedIso G (n + 1)).inv (s w)))) at hstep
                  rw [hinv, hsw, map_zero] at hstep
                  have hval : ((mooreNormalizedIso G (n + 1)).inv (s w)).1 =
                      (AlgebraicTopology.NormalizedMooreComplex.objX G (n + 1)).arrow (s w) := by
                    have := ConcreteCategory.congr_hom (mooreNormalizedIso_hom_arrow G (n + 1))
                      ((mooreNormalizedIso G (n + 1)).inv (s w))
                    change (AlgebraicTopology.NormalizedMooreComplex.objX G (n + 1)).arrow
                        ((mooreNormalizedIso G (n + 1)).hom ((mooreNormalizedIso G (n + 1)).inv (s w))) =
                      ((mooreNormalizedIso G (n + 1)).inv (s w)).1 at this
                    rw [hinv] at this
                    exact this.symm
                  rw [← hval]
                  exact hstep
                · obtain ⟨j, rfl⟩ := i.eq_succ_of_ne_zero hi
                  have hcomp := Subobject.factorThru_arrow _ _
                    (Subobject.finset_inf_arrow_factors Finset.univ
                      (fun k : Fin (n + 1) ↦ kernelSubobject (G.δ k.succ)) j (Finset.mem_univ j))
                  have hzero : (AlgebraicTopology.NormalizedMooreComplex.objX G (n + 1)).arrow ≫
                      G.δ j.succ = 0 := by
                    change (Finset.univ.inf fun k : Fin (n + 1) ↦ kernelSubobject (G.δ k.succ)).arrow ≫
                      G.δ j.succ = 0
                    rw [← hcomp, Category.assoc, kernelSubobject_arrow_comp, comp_zero]
                  exact ConcreteCategory.congr_hom hzero (s w)⟩
          map_zero' := Subtype.ext (by
            change (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow (s 0) = 0
            rw [map_zero, map_zero])
          map_add' := fun a b ↦ Subtype.ext (by
            change (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow (s (a + b)) =
              (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow (s a) +
                (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow (s b)
            rw [map_add, map_add]) })
      (fun {W} s hs ↦ by
        rw [← cancel_mono (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow,
          Category.assoc, Category.assoc, mooreNormalizedIso_hom_arrow]
        ext w
        rfl)
      (fun {W} s hs m hm ↦ by
        ext w
        have := ConcreteCategory.congr_hom
          (congrArg (· ≫ (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow) hm) w
        rw [Category.assoc, Category.assoc, mooreNormalizedIso_hom_arrow] at this
        exact this)
  have hcyclesN : IsLimit (KernelFork.ofι (N.iCycles n) (by
      show N.iCycles n ≫ N.d n (n - 1) = 0
      cases n with
      | zero => rw [HomologicalComplex.shape _ 0 0 (by simp)]; exact comp_zero
      | succ n => exact N.iCycles_d (n + 1) n)) := by
    cases n with
    | zero =>
      refine KernelFork.IsLimit.ofι (N.iCycles 0) _
        (fun {W} s _ ↦ s ≫ inv (N.iCycles 0))
        (fun {W} s _ ↦ by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
        (fun {W} s _ m hm ↦ by
          rw [← cancel_mono (N.iCycles 0), Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          exact hm)
    | succ n =>
      exact N.cyclesIsKernel (n + 1) n (by simp)
  let eCyc : AddCommGrpCat.of (mooreCycle G n) ≅ N.cycles n :=
    IsLimit.conePointUniqueUpToIso hcycles hcyclesN
  let dToCyc : AddCommGrpCat.of (mooreNormalized G (n + 1)) ⟶ AddCommGrpCat.of (mooreCycle G n) :=
    AddCommGrpCat.ofHom
      { toFun := fun (y : mooreNormalized G (n + 1)) ↦
          ⟨G.δ (0 : Fin (n + 2)) y.1,
            mooreBoundary_le_mooreCycle G n (show G.δ (0 : Fin (n + 2)) y.1 ∈ mooreBoundary G n from
              ⟨y.1, y.2, rfl⟩)⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b ↦ Subtype.ext (map_add _ _ _) }
  have htoCyc : dToCyc ≫ eCyc.hom =
      (mooreNormalizedIso G (n + 1)).hom ≫ N.toCycles (n + 1) n := by
    rw [← cancel_mono (N.iCycles n), Category.assoc, Category.assoc, HomologicalComplex.toCycles_i]
    have hfac : eCyc.hom ≫ N.iCycles n = toN :=
      IsLimit.conePointUniqueUpToIso_hom_comp hcycles hcyclesN WalkingParallelPair.zero
    rw [hfac, ← cancel_mono (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow,
      Category.assoc, Category.assoc]
    have hd : (mooreNormalizedIso G (n + 1)).hom ≫ N.d (n + 1) n =
        mooreNormalizedD G n ≫ (mooreNormalizedIso G n).hom :=
      (mooreNormalizedIso_d G n).symm
    have hstep1 : dToCyc ≫ mooreCycleToNormalized G n ≫
        (mooreNormalizedIso G n).hom ≫ (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow =
        dToCyc ≫ mooreCycleToNormalized G n ≫
          AddCommGrpCat.ofHom (mooreNormalized G n).subtype := by
      rw [mooreNormalizedIso_hom_arrow]
    have hstep2 : ((mooreNormalizedIso G (n + 1)).hom ≫ N.d (n + 1) n) ≫
        (AlgebraicTopology.NormalizedMooreComplex.objX G n).arrow =
        mooreNormalizedD G n ≫ AddCommGrpCat.ofHom (mooreNormalized G n).subtype := by
      rw [hd, Category.assoc, mooreNormalizedIso_hom_arrow]
    rw [hstep1, hstep2]
    ext ⟨y, hy⟩
    rfl
  let π : AddCommGrpCat.of (mooreCycle G n) ⟶ AddCommGrpCat.of (mooreHomology G n) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' _)
  have hπ_zero : dToCyc ≫ π = 0 := by
    ext ⟨y, hy⟩
    change QuotientAddGroup.mk (⟨G.δ 0 y, _⟩ : mooreCycle G n) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨y, hy, rfl⟩
  have hcolim : IsColimit (CokernelCofork.ofπ π hπ_zero) :=
    CokernelCofork.IsColimit.ofπ π hπ_zero
      (fun {W} s hs ↦ AddCommGrpCat.ofHom <|
        QuotientAddGroup.lift _ s.hom fun x hx ↦ by
          obtain ⟨y, hy, hy0⟩ := hx
          have := ConcreteCategory.congr_hom hs ⟨y, hy⟩
          have hx' : (⟨G.δ (0 : Fin (n + 2)) y,
              mooreBoundary_le_mooreCycle G n ⟨y, hy, rfl⟩⟩ : mooreCycle G n) = x :=
            Subtype.ext hy0
          rw [← hx']
          exact this)
      (fun {W} s hs ↦ by ext x; rfl)
      (fun {W} s hs m hm ↦ by
        ext x
        exact ConcreteCategory.congr_hom hm x)
  have h1 := N.homologyIsCokernel (n + 1) n (by simp)
  have hcolimN : IsColimit (CokernelCofork.ofπ (f := dToCyc) (eCyc.hom ≫ N.homologyπ n) (by
      rw [← Category.assoc, htoCyc, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ,
        comp_zero])) :=
    CokernelCofork.IsColimit.ofπ (f := dToCyc) (eCyc.hom ≫ N.homologyπ n)
      (by rw [← Category.assoc, htoCyc, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ,
        comp_zero])
      (fun {W} s hs ↦ h1.desc (CokernelCofork.ofπ (eCyc.inv ≫ s) (by
        rw [← cancel_epi (mooreNormalizedIso G (n + 1)).hom, comp_zero, ← Category.assoc,
          ← htoCyc, Category.assoc, Iso.hom_inv_id_assoc, hs])))
      (fun {W} s hs ↦ by
        have hfac : N.homologyπ n ≫ h1.desc (CokernelCofork.ofπ (eCyc.inv ≫ s) (by
            rw [← cancel_epi (mooreNormalizedIso G (n + 1)).hom, comp_zero, ← Category.assoc,
              ← htoCyc, Category.assoc, Iso.hom_inv_id_assoc, hs])) = eCyc.inv ≫ s :=
          h1.fac _ WalkingParallelPair.one
        rw [Category.assoc, hfac, Iso.hom_inv_id_assoc])
      (fun {W} s hs m hm ↦ Cofork.IsColimit.hom_ext h1 (by
        let cf : CokernelCofork (N.toCycles (n + 1) n) :=
          CokernelCofork.ofπ (eCyc.inv ≫ s) (by
            rw [← cancel_epi (mooreNormalizedIso G (n + 1)).hom, comp_zero, ← Category.assoc,
              ← htoCyc, Category.assoc, Iso.hom_inv_id_assoc, hs])
        have hfac : N.homologyπ n ≫ h1.desc cf = eCyc.inv ≫ s :=
          h1.fac cf WalkingParallelPair.one
        change N.homologyπ n ≫ m = N.homologyπ n ≫ h1.desc cf
        rw [hfac, ← cancel_epi eCyc.hom, ← Category.assoc]
        have hm' : (eCyc.hom ≫ N.homologyπ n) ≫ m = s := hm
        rw [hm', Iso.hom_inv_id_assoc]))
  exact IsColimit.coconePointUniqueUpToIso hcolim hcolimN

/-! #### Dold–Kan simplicial sets and their homotopy groups (`#3920#issuecomment-8021472441` §§2–3) -/

/-- The Kan simplicial set `forget (DK(K))` associated to a chain complex `K` of abelian groups
via Mathlib's inverse Dold–Kan functor `Abelian.DoldKan.Γ`. -/
abbrev doldKanSSet (K : ChainComplex AddCommGrpCat.{u} ℕ) : SSet.{u} :=
  forgetSSet (Abelian.DoldKan.Γ.obj K)

/-- The simplicial map `forget (DK(f))` induced by a chain map `f : K ⟶ L`. -/
abbrev doldKanSSetMap {K L : ChainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) :
    doldKanSSet K ⟶ doldKanSSet L :=
  Functor.whiskerRight (Abelian.DoldKan.Γ.map f) (forget AddCommGrpCat.{u})

/-- `doldKanSSet K` is always a Kan complex. -/
theorem kanComplex_doldKanSSet (K : ChainComplex AddCommGrpCat.{u} ℕ) :
    (doldKanSSet K).KanComplex :=
  kanComplex_forgetSSet (Abelian.DoldKan.Γ.obj K)

/-- Canonical isomorphism `AddCommGrpCat.of (mooreHomology (DK K) n) ≅ K.homology n` via
Mathlib's `Abelian.DoldKan.equivalence`. -/
def doldKanMooreHomologyIso (K : ChainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    AddCommGrpCat.of (mooreHomology (Abelian.DoldKan.Γ.obj K) n) ≅ K.homology n :=
  mooreHomologyIsoNormalizedHomology (Abelian.DoldKan.Γ.obj K) n ≪≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} _ n).mapIso
      (Abelian.DoldKan.equivalence.counitIso.app K)

/-- **Dold–Kan degree-0 homotopy identification.** `π₀ (doldKanSSet K) ≃ K.homology 0`. -/
def doldKanPiZeroEquivHomologyZero (K : ChainComplex AddCommGrpCat.{u} ℕ) :
    SSet.π₀ (doldKanSSet K) ≃ K.homology 0 :=
  (piZeroForgetSSetEquivMooreHomologyZero (Abelian.DoldKan.Γ.obj K)).trans
    (doldKanMooreHomologyIso K 0).addCommGroupIsoToAddEquiv.toEquiv

/-- **Dold–Kan positive-degree homotopy group isomorphism.**
For every chain complex `K : ChainComplex AddCommGrpCat ℕ` and every `n : ℕ`,
`SimplicialHomotopyGroup (doldKanSSet K) (n + 1) 0 ≃* Multiplicative (K.homology (n + 1))`. -/
def doldKanHomotopyGroupMulEquivHomology (K : ChainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    letI : (doldKanSSet K).KanComplex := kanComplex_doldKanSSet K
    SimplicialHomotopyGroup (doldKanSSet K) (n + 1) 0 ≃*
      Multiplicative (K.homology (n + 1)) :=
  letI : (doldKanSSet K).KanComplex := kanComplex_doldKanSSet K
  (simplicialHomotopyGroupMulEquivMooreHomology (Abelian.DoldKan.Γ.obj K) n).trans
    (doldKanMooreHomologyIso K (n + 1)).addCommGroupIsoToAddEquiv.toMultiplicative

/-- **Truncation of Dold–Kan simplicial sets.** If `K.homology m` is zero for all `m > n`, then
`doldKanSSet K` is an `n`-truncated Kan complex (hence `IsTruncatedObject n` in `spaces`). -/
theorem isHomotopyTruncated_doldKanSSet_of_vanishing_homology
    (K : ChainComplex AddCommGrpCat.{u} ℕ) (n : ℕ)
    (hH : ∀ m : ℕ, n < m → IsZero (K.homology m)) :
    letI : (doldKanSSet K).KanComplex := kanComplex_doldKanSSet K
    IsHomotopyTruncated (n : ℤ) (doldKanSSet K) := by
  let _ : (doldKanSSet K).KanComplex := kanComplex_doldKanSSet K
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  have hr : n < r := by omega
  have hzero : IsZero (AddCommGrpCat.of (mooreHomology (Abelian.DoldKan.Γ.obj K) r)) :=
    (hH r hr).of_iso (doldKanMooreHomologyIso K r)
  have hsub : Subsingleton (mooreHomology (Abelian.DoldKan.Γ.obj K) r) :=
    AddCommGrpCat.subsingleton_of_isZero hzero
  exact exists_simplex_extension_forgetSSet_of_subsingleton_mooreHomology _ r hsub a

/-- **Weak contractibility of acyclic Dold–Kan simplicial sets.** If `K.homology m` is zero for all
`m : ℕ`, then `doldKanSSet K` is `(-2)`-truncated (weakly contractible). -/
theorem isHomotopyTruncated_neg_two_doldKanSSet_of_acyclic
    (K : ChainComplex AddCommGrpCat.{u} ℕ) (hH : ∀ m : ℕ, IsZero (K.homology m)) :
    letI : (doldKanSSet K).KanComplex := kanComplex_doldKanSSet K
    IsHomotopyTruncated (-2 : ℤ) (doldKanSSet K) := by
  let _ : (doldKanSSet K).KanComplex := kanComplex_doldKanSSet K
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m _ a
  cases m with
  | zero =>
    refine ⟨SSet.yonedaEquiv.symm (0 : (doldKanSSet K) _⦋0⦌), ?_⟩
    ext
  | succ r =>
    have hzero : IsZero (AddCommGrpCat.of (mooreHomology (Abelian.DoldKan.Γ.obj K) r)) :=
      (hH r).of_iso (doldKanMooreHomologyIso K r)
    have hsub : Subsingleton (mooreHomology (Abelian.DoldKan.Γ.obj K) r) :=
      AddCommGrpCat.subsingleton_of_isZero hzero
    exact exists_simplex_extension_forgetSSet_of_subsingleton_mooreHomology _ r hsub a

/-- **Connectivity of Dold–Kan simplicial sets in `spaces`.** If `K.homology m` is zero for all
`m < n`, then `spaces.ofKan (KanCat.of (doldKanSSet K))` is `n`-connective in `spaces`. -/
theorem isNConnectiveObject_doldKanSSet_of_vanishing_below
    (K : ChainComplex AddCommGrpCat.{u} ℕ) (n : ℕ)
    (hH : ∀ m : ℕ, m < n → IsZero (K.homology m)) :
    letI : (doldKanSSet K).KanComplex := kanComplex_doldKanSSet K
    IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ))
      (spaces.ofKan (KanCat.of (doldKanSSet K))) := by
  let _ : (doldKanSSet K).KanComplex := kanComplex_doldKanSSet K
  let p : KanCat.of (doldKanSSet K) ⟶ onePointSpace.{u} :=
    ObjectProperty.homMk ((Functor.isTerminalConst _ Types.isTerminalPUnit).from _)
  rw [isNConnectiveObject_iff_exists]
  refine ⟨spaces.ofKan onePointSpace.{u}, spacesEdgeOfHom p, isFinal_onePointSpace, ?_⟩
  refine isNConnective_spacesEdgeOfHom_of_hasLiftingProperty p _ fun k hk ↦ ?_
  have hkn : k ≤ n := by exact_mod_cast hk
  refine ⟨fun {a b} sq ↦ ?_⟩
  cases k with
  | zero =>
    refine ⟨⟨SSet.yonedaEquiv.symm (0 : (doldKanSSet K) _⦋0⦌), ?_, ?_⟩⟩
    · ext
    · exact (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
  | succ r =>
    have hr : r < n := by omega
    have hzero : IsZero (AddCommGrpCat.of (mooreHomology (Abelian.DoldKan.Γ.obj K) r)) :=
      (hH r hr).of_iso (doldKanMooreHomologyIso K r)
    have hsub : Subsingleton (mooreHomology (Abelian.DoldKan.Γ.obj K) r) :=
      AddCommGrpCat.subsingleton_of_isZero hzero
    obtain ⟨φ, hφ⟩ := exists_simplex_extension_forgetSSet_of_subsingleton_mooreHomology _ r hsub a
    exact ⟨⟨φ, hφ, (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _⟩⟩

end MooreAndDoldKan

/-! ### Section 3: Truncated injective resolution chain complex `D_n`, brutal truncations, and arbitrary-site Dold–Kan cohomology -/

section TruncatedResolutionChain

set_option backward.isDefEq.respectTransparency false

universe uA vA

variable {𝒜 : Type uA} [Category.{vA} 𝒜] [Abelian 𝒜]

/-- Single-degree chain complex concentrated in degree `n` with object `M`, via Mathlib's
`HomologicalComplex.single`. -/
abbrev singleChainObj (M : 𝒜) (n : ℕ) : ChainComplex 𝒜 ℕ :=
  (HomologicalComplex.single 𝒜 (ComplexShape.down ℕ) n).obj M

/-- **Truncated injective resolution chain complex `D_n(A)` (`#3920#issuecomment-8021472441` §2).**
For an injective resolution `I : InjectiveResolution A` and `n : ℕ`:
- `D_0 = Z^n(I•) = I.cocomplex.cycles n`
- `D_k = I^{n - k}` for `1 ≤ k ≤ n`
- `D_k = 0` for `k > n`
with differentials coming from `I.cocomplex` (`d_1 = toCycles (n - 1) n`, `d_{k+1} = d (n - k - 1) (n - k)`). -/
abbrev truncatedResolutionObj {A : 𝒜} (I : InjectiveResolution A) (n k : ℕ) : 𝒜 :=
  match k with
  | 0 => I.cocomplex.cycles n
  | k + 1 => if k + 1 ≤ n then I.cocomplex.X (n - (k + 1)) else 0

/-- Differential `d_{k+1} : D_{k+1} ⟶ D_k` of `truncatedResolutionChain I n`. -/
def truncatedResolutionD {A : 𝒜} (I : InjectiveResolution A) (n k : ℕ) :
    truncatedResolutionObj I n (k + 1) ⟶ truncatedResolutionObj I n k :=
  match k with
  | 0 =>
    if hn : 1 ≤ n then
      eqToHom (by simp [truncatedResolutionObj, hn]) ≫ I.cocomplex.toCycles (n - 1) n
    else 0
  | k + 1 =>
    if hle : k + 2 ≤ n then
      have hk : k + 1 ≤ n := by omega
      eqToHom (by simp [truncatedResolutionObj, hle]) ≫
        I.cocomplex.d (n - (k + 2)) (n - (k + 1)) ≫
        eqToHom (by simp [truncatedResolutionObj, hk])
    else 0

theorem truncatedResolutionD_comp {A : 𝒜} (I : InjectiveResolution A) (n k : ℕ) :
    truncatedResolutionD I n (k + 1) ≫ truncatedResolutionD I n k = 0 := by
  cases k with
  | zero =>
    dsimp only [truncatedResolutionD]
    split_ifs with hle hn
    · have hcomp : I.cocomplex.d (n - 2) (n - 1) ≫ I.cocomplex.toCycles (n - 1) n = 0 := by
        rw [← cancel_mono (I.cocomplex.iCycles n), Category.assoc, HomologicalComplex.toCycles_i,
          HomologicalComplex.d_comp_d, zero_comp]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hcomp, comp_zero]
    · omega
    · rw [zero_comp]
    · rw [zero_comp]
  | succ k =>
    dsimp only [truncatedResolutionD]
    split_ifs with hle1 hle2
    · have hcomp : I.cocomplex.d (n - (k + 3)) (n - (k + 2)) ≫
          I.cocomplex.d (n - (k + 2)) (n - (k + 1)) = 0 :=
        HomologicalComplex.d_comp_d I.cocomplex _ _ _
      rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        reassoc_of% hcomp, zero_comp, comp_zero]
    · omega
    · rw [zero_comp]
    · rw [zero_comp]

/-- The homological chain complex `D_n(A)` (`#3920#issuecomment-8021472441` §2) built from an
injective resolution `I : InjectiveResolution A`. -/
@[expose]
def truncatedResolutionChain {A : 𝒜} (I : InjectiveResolution A) (n : ℕ) : ChainComplex 𝒜 ℕ :=
  ChainComplex.of (truncatedResolutionObj I n) (truncatedResolutionD I n)
    (truncatedResolutionD_comp I n)

@[simp]
theorem truncatedResolutionChain_X {A : 𝒜} (I : InjectiveResolution A) (n k : ℕ) :
    (truncatedResolutionChain I n).X k = truncatedResolutionObj I n k := rfl

@[simp]
theorem truncatedResolutionChain_d {A : 𝒜} (I : InjectiveResolution A) (n k : ℕ) :
    (truncatedResolutionChain I n).d (k + 1) k = truncatedResolutionD I n k := by
  dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _

/-- Helper: if `K.X k` is zero, then `K.homology k` is zero. -/
private theorem isZero_homology_of_isZero_X (K : ChainComplex 𝒜 ℕ) (k : ℕ) (hX : IsZero (K.X k)) :
    IsZero (K.homology k) :=
  (HomologicalComplex.exactAt_iff_isZero_homology K k).1
    ((HomologicalComplex.exactAt_iff K k).2 (ShortComplex.exact_of_isZero_X₂ _ hX))

/-- Exactness of `D_n(A)` in degree `0`: `H_0(D_{n+1}(A)) = 0` in the abelian category `𝒜`. -/
theorem isZero_homology_zero_truncatedResolutionChain {A : 𝒜} (I : InjectiveResolution A) (n : ℕ) :
    IsZero ((truncatedResolutionChain I (n + 1)).homology 0) := by
  let D := truncatedResolutionChain I (n + 1)
  have hepi_d : Epi (D.d 1 0) := by
    have hd : D.d 1 0 = truncatedResolutionD I (n + 1) 0 := by
      dsimp only [D, truncatedResolutionChain]
      exact ChainComplex.of_d _ _ _
    rw [hd]
    dsimp only [truncatedResolutionD]
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    simp only [h1, ↓reduceDIte]
    have hEpi : Epi (I.cocomplex.toCycles n (n + 1)) := by
      cases n with
      | zero => exact (TruncatedInjectiveResolution.shortExact_headShortComplex I).epi_g
      | succ m => exact (TruncatedInjectiveResolution.shortExact_stepShortComplex I m).epi_g
    have : Epi (I.cocomplex.toCycles (n + 1 - 1) (n + 1)) := by
      simpa [Nat.add_sub_cancel] using hEpi
    have : Epi (eqToHom (by simp [truncatedResolutionObj, h1] :
        truncatedResolutionObj I (n + 1) 1 = I.cocomplex.X (n + 1 - 1))) := IsIso.epi_of_iso _
    exact epi_comp _ _
  have : Epi (D.toCycles 1 0) := by
    have h : D.toCycles 1 0 ≫ D.iCycles 0 = D.d 1 0 := HomologicalComplex.toCycles_i D 1 0
    have : IsIso (D.iCycles 0) := inferInstance
    have : Epi (D.toCycles 1 0 ≫ D.iCycles 0) := by rw [h]; exact hepi_d
    have h2 : Epi ((D.toCycles 1 0 ≫ D.iCycles 0) ≫ inv (D.iCycles 0)) := inferInstance
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h2
    exact h2
  have hcolim := D.homologyIsCokernel 1 0 (by simp)
  have hπ0 : D.homologyπ 0 = 0 := (cancel_epi (D.toCycles 1 0)).1
    (by rw [HomologicalComplex.toCycles_comp_homologyπ, comp_zero])
  have hid0 : 𝟙 (D.homology 0) = 0 := Cofork.IsColimit.hom_ext hcolim (by
    change D.homologyπ 0 ≫ 𝟙 (D.homology 0) = D.homologyπ 0 ≫ 0
    rw [Category.comp_id, comp_zero, hπ0])
  exact (Limits.IsZero.iff_id_eq_zero _).2 hid0

/-- Exactness of `D_n(A)` above degree `n`: `H_k(D_n(A)) = 0` for `k > n`. -/
theorem isZero_homology_gt_truncatedResolutionChain {A : 𝒜} (I : InjectiveResolution A)
    (n k : ℕ) (hk : n < k) :
    IsZero ((truncatedResolutionChain I n).homology k) := by
  refine isZero_homology_of_isZero_X _ k ?_
  cases k with
  | zero => omega
  | succ k =>
    change IsZero (truncatedResolutionObj I n (k + 1))
    dsimp only [truncatedResolutionObj]
    have hnot : ¬ k + 1 ≤ n := by omega
    simp only [hnot, ↓reduceIte]
    exact isZero_zero 𝒜

/-- Exactness of `D_n(A)` in degree `n`: `H_n(D_n(A)) ≅ A` for `n ≥ 1`. -/
def homologySelfIsoTruncatedResolutionChain {A : 𝒜} (I : InjectiveResolution A) (n : ℕ) :
    (truncatedResolutionChain I (n + 1)).homology (n + 1) ≅ A := by
  let D := truncatedResolutionChain I (n + 1)
  have hprev : IsZero (D.X (n + 2)) := by
    change IsZero (truncatedResolutionObj I (n + 1) (n + 2))
    dsimp only [truncatedResolutionObj]
    have hnot : ¬ n + 2 ≤ n + 1 := by omega
    simp only [hnot, ↓reduceIte]
    exact isZero_zero 𝒜
  have hzero_f : D.toCycles (n + 2) (n + 1) = 0 := hprev.eq_of_src _ _
  let eX : I.cocomplex.X 0 ≅ D.X (n + 1) :=
    eqToIso (by simp [D, truncatedResolutionChain, truncatedResolutionObj])
  have hker : IsLimit (KernelFork.ofι (f := D.d (n + 1) n) (I.ι.f 0 ≫ eX.hom)
      (by
        rw [Category.assoc]
        have hd : D.d (n + 1) n = truncatedResolutionD I (n + 1) n := by
          dsimp only [D, truncatedResolutionChain]
          exact ChainComplex.of_d _ _ _
        rw [hd]
        cases n with
        | zero =>
          dsimp only [truncatedResolutionD]
          simp only [le_refl, ↓reduceDIte]
          have h0 : I.ι.f 0 ≫ I.cocomplex.toCycles 0 1 = 0 :=
            (TruncatedInjectiveResolution.headShortComplex I).zero
          change I.ι.f 0 ≫ eX.hom ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj]) ≫
            I.cocomplex.toCycles 0 1 = 0
          have heq : eX.hom ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
              D.X 1 = I.cocomplex.X 0) = 𝟙 (I.cocomplex.X 0) :=
            eqToHom_trans (by simp [D, truncatedResolutionChain, truncatedResolutionObj]) _
          rw [← Category.assoc eX.hom, heq, Category.id_comp, h0]
        | succ m =>
          dsimp only [truncatedResolutionD]
          have hle : m + 2 ≤ m + 2 := le_rfl
          simp only [hle, ↓reduceDIte]
          have h0 : I.ι.f 0 ≫ I.cocomplex.d 0 1 = 0 := I.ι_f_zero_comp_complex_d
          have hsub0 : m + 1 + 1 - (m + 2) = 0 := by omega
          have hsub1 : m + 1 + 1 - (m + 1) = 1 := by omega
          have heq : eX.hom ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
              D.X (m + 2) = I.cocomplex.X (m + 1 + 1 - (m + 2))) =
              eqToHom (by rw [hsub0]) :=
            eqToHom_trans (by simp [D, truncatedResolutionChain, truncatedResolutionObj]) _
          rw [← Category.assoc eX.hom, heq]
          have hcomp : ∀ {a b : ℕ} (ha : a = 0) (hb : b = 1),
              I.ι.f 0 ≫ eqToHom (by rw [ha]) ≫ I.cocomplex.d a b = 0 := by
            rintro _ _ rfl rfl
            simp [h0]
          have hfin := congrArg (· ≫ eqToHom (by simp [D, truncatedResolutionChain,
            truncatedResolutionObj] :
              I.cocomplex.X (m + 1 + 1 - (m + 1)) = D.X (m + 1))) (hcomp hsub0 hsub1)
          simp only [Category.assoc, zero_comp] at hfin
          exact hfin)) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun {W} s hs ↦ I.isLimitKernelFork.lift (KernelFork.ofι (s ≫ eX.inv) (by
        have hd : D.d (n + 1) n = truncatedResolutionD I (n + 1) n := by
          dsimp only [D, truncatedResolutionChain]
          exact ChainComplex.of_d _ _ _
        rw [hd] at hs
        cases n with
        | zero =>
          dsimp only [truncatedResolutionD] at hs
          simp only [le_refl, ↓reduceDIte] at hs
          have hs' : s ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
              D.X 1 = I.cocomplex.X 0) ≫ I.cocomplex.toCycles 0 1 = 0 := hs
          have h1 : (s ≫ eX.inv) ≫ I.cocomplex.toCycles 0 1 = 0 := by
            rw [Category.assoc, show eX.inv = eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj]) from rfl]; exact hs'
          rw [← HomologicalComplex.toCycles_i (K := I.cocomplex) 0 1, ← Category.assoc, h1, zero_comp]
        | succ m =>
          dsimp only [truncatedResolutionD] at hs
          have hle : m + 2 ≤ m + 2 := le_rfl
          simp only [hle, ↓reduceDIte] at hs
          have hsub0 : m + 1 + 1 - (m + 2) = 0 := by omega
          have hsub1 : m + 1 + 1 - (m + 1) = 1 := by omega
          have h1 : s ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
              D.X (m + 2) = I.cocomplex.X (m + 1 + 1 - (m + 2))) ≫
              I.cocomplex.d (m + 1 + 1 - (m + 2)) (m + 1 + 1 - (m + 1)) = 0 := by
            rw [← cancel_mono (eqToHom (by simp [truncatedResolutionObj] :
              I.cocomplex.X (m + 1 + 1 - (m + 1)) = truncatedResolutionObj I (m + 2) (m + 1))),
              Category.assoc, Category.assoc, zero_comp]
            exact hs
          have heq : eX.inv = eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
              D.X (m + 2) = I.cocomplex.X 0) := rfl
          rw [Category.assoc, heq]
          have htr : ∀ {a b : ℕ} (ha : a = 0) (hb : b = 1)
              (hX : D.X (m + 2) = I.cocomplex.X a),
              s ≫ eqToHom hX ≫ I.cocomplex.d a b = 0 →
              s ≫ eqToHom (hX.trans (by rw [ha])) ≫ I.cocomplex.d 0 1 = 0 := by
            rintro _ _ rfl rfl hX h
            exact h
          exact htr hsub0 hsub1 _ h1)))
      (fun {W} s hs ↦ by
        have hkf_w : (s ≫ eX.inv) ≫ I.cocomplex.d 0 1 = 0 := by
          have hd : D.d (n + 1) n = truncatedResolutionD I (n + 1) n := ChainComplex.of_d _ _ _
          rw [hd] at hs
          cases n with
          | zero =>
            dsimp only [truncatedResolutionD] at hs
            simp only [le_refl, ↓reduceDIte] at hs
            have h1 : (s ≫ eX.inv) ≫ I.cocomplex.toCycles 0 1 = 0 := by
              have hs' : s ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
                  D.X 1 = I.cocomplex.X 0) ≫ I.cocomplex.toCycles 0 1 = 0 := hs
              rw [Category.assoc, show eX.inv = eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj]) from rfl]; exact hs'
            rw [← HomologicalComplex.toCycles_i (K := I.cocomplex) 0 1, ← Category.assoc, h1, zero_comp]
          | succ m =>
            dsimp only [truncatedResolutionD] at hs
            have hle : m + 2 ≤ m + 2 := le_rfl
            simp only [hle, ↓reduceDIte] at hs
            have hsub0 : m + 1 + 1 - (m + 2) = 0 := by omega
            have hsub1 : m + 1 + 1 - (m + 1) = 1 := by omega
            have h1 : s ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
                D.X (m + 2) = I.cocomplex.X (m + 1 + 1 - (m + 2))) ≫
                I.cocomplex.d (m + 1 + 1 - (m + 2)) (m + 1 + 1 - (m + 1)) = 0 := by
              rw [← cancel_mono (eqToHom (by simp [truncatedResolutionObj] :
                I.cocomplex.X (m + 1 + 1 - (m + 1)) = truncatedResolutionObj I (m + 2) (m + 1))),
                Category.assoc, Category.assoc, zero_comp]
              exact hs
            have heq : eX.inv = eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
                D.X (m + 2) = I.cocomplex.X 0) := rfl
            rw [Category.assoc, heq]
            have htr : ∀ {a b : ℕ} (ha : a = 0) (hb : b = 1)
                (hX : D.X (m + 2) = I.cocomplex.X a),
                s ≫ eqToHom hX ≫ I.cocomplex.d a b = 0 →
                s ≫ eqToHom (hX.trans (by rw [ha])) ≫ I.cocomplex.d 0 1 = 0 := by
              rintro _ _ rfl rfl hX h
              exact h
            exact htr hsub0 hsub1 _ h1
        let kf : KernelFork (I.cocomplex.d 0 1) := KernelFork.ofι (s ≫ eX.inv) hkf_w
        have hfac : I.isLimitKernelFork.lift kf ≫ I.ι.f 0 = s ≫ eX.inv :=
          I.isLimitKernelFork.fac kf WalkingParallelPair.zero
        change I.isLimitKernelFork.lift kf ≫ I.ι.f 0 ≫ eX.hom = s
        rw [← Category.assoc, hfac, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun {W} s hs m hm ↦ Fork.IsLimit.hom_ext I.isLimitKernelFork (by
        have hkf_w : (s ≫ eX.inv) ≫ I.cocomplex.d 0 1 = 0 := by
          have hd : D.d (n + 1) n = truncatedResolutionD I (n + 1) n := ChainComplex.of_d _ _ _
          rw [hd] at hs
          cases n with
          | zero =>
            dsimp only [truncatedResolutionD] at hs
            simp only [le_refl, ↓reduceDIte] at hs
            have h1 : (s ≫ eX.inv) ≫ I.cocomplex.toCycles 0 1 = 0 := by
              have hs' : s ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
                  D.X 1 = I.cocomplex.X 0) ≫ I.cocomplex.toCycles 0 1 = 0 := hs
              rw [Category.assoc, show eX.inv = eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj]) from rfl]; exact hs'
            rw [← HomologicalComplex.toCycles_i (K := I.cocomplex) 0 1, ← Category.assoc, h1, zero_comp]
          | succ m =>
            dsimp only [truncatedResolutionD] at hs
            have hle : m + 2 ≤ m + 2 := le_rfl
            simp only [hle, ↓reduceDIte] at hs
            have hsub0 : m + 1 + 1 - (m + 2) = 0 := by omega
            have hsub1 : m + 1 + 1 - (m + 1) = 1 := by omega
            have h1 : s ≫ eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
                D.X (m + 2) = I.cocomplex.X (m + 1 + 1 - (m + 2))) ≫
                I.cocomplex.d (m + 1 + 1 - (m + 2)) (m + 1 + 1 - (m + 1)) = 0 := by
              rw [← cancel_mono (eqToHom (by simp [truncatedResolutionObj] :
                I.cocomplex.X (m + 1 + 1 - (m + 1)) = truncatedResolutionObj I (m + 2) (m + 1))),
                Category.assoc, Category.assoc, zero_comp]
              exact hs
            have heq : eX.inv = eqToHom (by simp [D, truncatedResolutionChain, truncatedResolutionObj] :
                D.X (m + 2) = I.cocomplex.X 0) := rfl
            rw [Category.assoc, heq]
            have htr : ∀ {a b : ℕ} (ha : a = 0) (hb : b = 1)
                (hX : D.X (m + 2) = I.cocomplex.X a),
                s ≫ eqToHom hX ≫ I.cocomplex.d a b = 0 →
                s ≫ eqToHom (hX.trans (by rw [ha])) ≫ I.cocomplex.d 0 1 = 0 := by
              rintro _ _ rfl rfl hX h
              exact h
            exact htr hsub0 hsub1 _ h1
        let kf : KernelFork (I.cocomplex.d 0 1) := KernelFork.ofι (s ≫ eX.inv) hkf_w
        have hfac : I.isLimitKernelFork.lift kf ≫ I.ι.f 0 = s ≫ eX.inv :=
          I.isLimitKernelFork.fac kf WalkingParallelPair.zero
        change m ≫ I.ι.f 0 = I.isLimitKernelFork.lift kf ≫ I.ι.f 0
        rw [hfac, ← cancel_mono eX.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
        exact hm))
  have hcyc : D.cycles (n + 1) ≅ A :=
    IsLimit.conePointUniqueUpToIso (D.cyclesIsKernel (n + 1) n (by simp)) hker
  have hcolim := D.homologyIsCokernel (n + 2) (n + 1) (by simp)
  have hcolim_id : IsColimit (CokernelCofork.ofπ (f := D.toCycles (n + 2) (n + 1))
      (𝟙 (D.cycles (n + 1))) (by rw [hzero_f, zero_comp])) :=
    CokernelCofork.IsColimit.ofπ (𝟙 _) _ (fun s _ ↦ s) (fun _ _ ↦ Category.id_comp _)
      (fun _ _ m hm ↦ (Category.id_comp m).symm.trans hm)
  have hhom : D.homology (n + 1) ≅ D.cycles (n + 1) :=
    IsColimit.coconePointUniqueUpToIso hcolim hcolim_id
  exact hhom ≪≫ hcyc

/-- **Brutal lower chain truncation `D_{\le j}` (`#3920#issuecomment-8021472441` §2).**
Keeps degrees `k ≤ j` and puts `0` in degrees `k > j`. -/
abbrev brutalTruncObj (K : ChainComplex 𝒜 ℕ) (j k : ℕ) : 𝒜 :=
  if k ≤ j then K.X k else 0

def brutalTruncD (K : ChainComplex 𝒜 ℕ) (j k : ℕ) :
    brutalTruncObj K j (k + 1) ⟶ brutalTruncObj K j k :=
  if h : k + 1 ≤ j then
    have hk : k ≤ j := by omega
    eqToHom (by simp [brutalTruncObj, h]) ≫ K.d (k + 1) k ≫
      eqToHom (by simp [brutalTruncObj, hk])
  else 0

theorem brutalTruncD_comp (K : ChainComplex 𝒜 ℕ) (j k : ℕ) :
    brutalTruncD K j (k + 1) ≫ brutalTruncD K j k = 0 := by
  unfold brutalTruncD
  split_ifs with h1 h2
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
  · omega
  · rw [zero_comp]
  · rw [zero_comp]

/-- The brutal lower truncation chain complex `K_{\le j}`. -/
@[expose]
def brutalTrunc (K : ChainComplex 𝒜 ℕ) (j : ℕ) : ChainComplex 𝒜 ℕ :=
  ChainComplex.of (brutalTruncObj K j) (brutalTruncD K j) (brutalTruncD_comp K j)

@[simp]
theorem brutalTrunc_X (K : ChainComplex 𝒜 ℕ) (j k : ℕ) :
    (brutalTrunc K j).X k = brutalTruncObj K j k := rfl

@[simp]
theorem brutalTrunc_d (K : ChainComplex 𝒜 ℕ) (j k : ℕ) :
    (brutalTrunc K j).d (k + 1) k = brutalTruncD K j k := by
  dsimp only [brutalTrunc]; exact ChainComplex.of_d _ _ _

/-- Inclusion `K_{\le j} ⟶ K_{\le j + 1}`. -/
def brutalTruncIncl (K : ChainComplex 𝒜 ℕ) (j : ℕ) :
    brutalTrunc K j ⟶ brutalTrunc K (j + 1) :=
  ChainComplex.ofHom
    (fun k ↦ if h : k ≤ j then
      eqToHom (by simp [brutalTrunc, brutalTruncObj, h, show k ≤ j + 1 by omega])
    else 0)
    (fun k ↦ by
      have hd1 : (brutalTrunc K j).d (k + 1) k = brutalTruncD K j k := by
        dsimp only [brutalTrunc]; exact ChainComplex.of_d _ _ _
      have hd2 : (brutalTrunc K (j + 1)).d (k + 1) k = brutalTruncD K (j + 1) k := by
        dsimp only [brutalTrunc]; exact ChainComplex.of_d _ _ _
      rw [hd1, hd2]
      dsimp only [brutalTruncD]
      split_ifs with h1 h2 h3 h4
      · simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      · omega
      · omega
      · omega
      · rw [zero_comp, zero_comp]
      · rw [zero_comp, zero_comp]
      · exact (zero_comp.trans zero_comp.symm)
      · exact (zero_comp.trans zero_comp.symm))

/-- Quotient `K_{\le j + 1} ⟶ K_{j + 1}[j + 1]` onto the top degree `j + 1`. -/
def brutalTruncProj (K : ChainComplex 𝒜 ℕ) (j : ℕ) :
    brutalTrunc K (j + 1) ⟶ singleChainObj (K.X (j + 1)) (j + 1) :=
  ChainComplex.ofHom
    (fun k ↦ if h : k = j + 1 then
      eqToHom (by rw [h]; simp [brutalTrunc, brutalTruncObj]) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) (j + 1) (K.X (j + 1))).inv ≫
        eqToHom (by rw [h])
    else 0)
    (fun k ↦ by
      have hd1 : (brutalTrunc K (j + 1)).d (k + 1) k = brutalTruncD K (j + 1) k := by
        dsimp only [brutalTrunc]; exact ChainComplex.of_d _ _ _
      rw [hd1]
      have hd0 : (singleChainObj (K.X (j + 1)) (j + 1)).d (k + 1) k = 0 := by
        by_cases h1 : k = j + 1
        · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) (j + 1)
            (K.X (j + 1)) (k + 1) (by omega)).eq_of_src _ _
        · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) (j + 1)
            (K.X (j + 1)) k h1).eq_of_tgt _ _
      rw [hd0, comp_zero]
      by_cases h1 : k = j + 1
      · have hnot : ¬ k + 1 ≤ j + 1 := by omega
        dsimp only [brutalTruncD]
        simp only [hnot, ↓reduceDIte]
        rw [zero_comp]
      · simp only [h1, ↓reduceDIte]
        rw [comp_zero])

/-- **Degreewise split exactness of brutal truncations (`#3920#issuecomment-8021472441` §2).**
In every degree `k : ℕ`, the projection `(brutalTruncProj K j).f k` is a split epimorphism
(hence preserved by ANY additive functor, including `Γ_P` for any discrete presheaf `P`). -/
def brutalTruncProj_splitEpi (K : ChainComplex 𝒜 ℕ) (j k : ℕ) :
    SplitEpi ((brutalTruncProj K j).f k) := by
  by_cases h : k = j + 1
  · subst h
    refine
      { section_ :=
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) (j + 1) (K.X (j + 1))).hom ≫
          eqToHom (by simp [brutalTrunc, brutalTruncObj])
        id := by
          dsimp [brutalTruncProj]
          simp }
  · refine { section_ := 0, id := ?_ }
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) (j + 1)
      (K.X (j + 1)) k h).eq_of_src _ _

/-- **Arbitrary-site Dold–Kan global-sections cohomology identification
(`#3920#issuecomment-8021472441` §4).**
For **any** small site `(C, J)` (no terminal object needed), any abelian sheaf `A`, any injective
resolution `I : InjectiveResolution A`, and any `n : ℕ`,
`π₀ (forget (DK (Γ_1 (D_{n+1}(A))))) ≃ Sheaf.H A (n + 1)`. -/
def doldKanGlobalSectionsPiZeroEquivSheafH {C : Type v} [SmallCategory.{v} C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    {A : Sheaf J AddCommGrpCat.{v}} (I : InjectiveResolution A) (n : ℕ) :
    letI := arbitrarySiteGlobalSectionsFunctor_additive J
    SSet.π₀ (doldKanSSet (((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex _).obj
      (truncatedResolutionChain I (n + 1)))) ≃ Sheaf.H A (n + 1) := by
  letI := arbitrarySiteGlobalSectionsFunctor_additive J
  let Γ₁ := arbitrarySiteGlobalSectionsFunctor J
  let K := (Γ₁.mapHomologicalComplex (ComplexShape.down ℕ)).obj (truncatedResolutionChain I (n + 1))
  have : IsIso (K.iCycles 0) := inferInstance
  let e₀ : K.homology 0 ≅ cokernel (K.d 1 0) :=
    (IsColimit.coconePointUniqueUpToIso
      (K.homologyIsCokernel 1 0 (by simp))
      (isColimitCokernelOfIso (asIso (K.iCycles 0)) (HomologicalComplex.toCycles_i K 1 0)
        (w := cokernel.condition (K.d 1 0)) (cokernelIsCokernel (K.d 1 0))))
  let R := TruncatedInjectiveResolution.ofInjectiveResolution I n
  have hlastI : R.lastInjective = I.cocomplex.X n := by
    cases n with
    | zero => rfl
    | succ m =>
      simpa [R, TruncatedInjectiveResolution.ofInjectiveResolution,
        TruncatedInjectiveResolution.lastInjective] using
        TruncatedInjectiveResolution.ofInjectiveResolutionTail_lastInjective I 0 m
  have hlastT : R.tailObj = I.cocomplex.cycles (n + 1) := by
    cases n with
    | zero => rfl
    | succ m =>
      simpa [R, TruncatedInjectiveResolution.ofInjectiveResolution,
        TruncatedInjectiveResolution.tailObj] using
        TruncatedInjectiveResolution.ofInjectiveResolutionTail_tailObj I 0 m
  have hlastM : eqToHom hlastI.symm ≫ R.lastMap ≫ eqToHom hlastT = I.cocomplex.toCycles n (n + 1) := by
    cases n with
    | zero =>
      change eqToHom (rfl : I.cocomplex.X 0 = I.cocomplex.X 0) ≫
        I.cocomplex.toCycles 0 1 ≫
        eqToHom (rfl : I.cocomplex.cycles 1 = I.cocomplex.cycles 1) = I.cocomplex.toCycles 0 1
      rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    | succ m =>
      have htail : ∀ (k m : ℕ),
          eqToHom (TruncatedInjectiveResolution.ofInjectiveResolutionTail_lastInjective I k m).symm ≫
            (TruncatedInjectiveResolution.ofInjectiveResolutionTail I k m).lastMap ≫
            eqToHom (TruncatedInjectiveResolution.ofInjectiveResolutionTail_tailObj I k m) =
            I.cocomplex.toCycles (k + m + 1) (k + m + 2) := by
        intro k m
        induction m generalizing k with
        | zero =>
          change eqToHom (rfl : I.cocomplex.X (k + 1) = I.cocomplex.X (k + 1)) ≫
            I.cocomplex.toCycles (k + 1) (k + 2) ≫
            eqToHom (rfl : I.cocomplex.cycles (k + 2) = I.cocomplex.cycles (k + 2)) =
            I.cocomplex.toCycles (k + 1) (k + 2)
          rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
        | succ m ih =>
          have h1 := ih (k + 1)
          have hshift : ∀ {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
              {X Y : Sheaf J AddCommGrpCat.{v}} (g : X ⟶ Y)
              (hX : X = I.cocomplex.X a) (hY : Y = I.cocomplex.cycles b),
              eqToHom hX.symm ≫ g ≫ eqToHom hY = I.cocomplex.toCycles a b →
              eqToHom (hX.trans (by rw [ha])).symm ≫ g ≫ eqToHom (hY.trans (by rw [hb])) =
                I.cocomplex.toCycles a' b' := by
            rintro _ _ _ _ rfl rfl _ _ _ _ _ h
            exact h
          exact hshift (by omega) (by omega)
            (TruncatedInjectiveResolution.ofInjectiveResolutionTail I (k + 1) m).lastMap
            (TruncatedInjectiveResolution.ofInjectiveResolutionTail_lastInjective I (k + 1) m)
            (TruncatedInjectiveResolution.ofInjectiveResolutionTail_tailObj I (k + 1) m) h1
      have h0 := htail 0 m
      have hshift0 : ∀ {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
          {X Y : Sheaf J AddCommGrpCat.{v}} (g : X ⟶ Y)
          (hX : X = I.cocomplex.X a) (hY : Y = I.cocomplex.cycles b),
          eqToHom hX.symm ≫ g ≫ eqToHom hY = I.cocomplex.toCycles a b →
          eqToHom (hX.trans (by rw [ha])).symm ≫ g ≫ eqToHom (hY.trans (by rw [hb])) =
            I.cocomplex.toCycles a' b' := by
        rintro _ _ _ _ rfl rfl _ _ _ _ _ h
        exact h
      exact hshift0 (by omega) (by omega) R.lastMap
        (TruncatedInjectiveResolution.ofInjectiveResolutionTail_lastInjective I 0 m)
        (TruncatedInjectiveResolution.ofInjectiveResolutionTail_tailObj I 0 m) h0
  let eDom : K.X 1 ≅ Γ₁.obj R.lastInjective :=
    Γ₁.mapIso (eqToIso (by simp [truncatedResolutionChain, truncatedResolutionObj, hlastI]))
  let eCod : K.X 0 ≅ Γ₁.obj R.tailObj :=
    Γ₁.mapIso (eqToIso (by simp [truncatedResolutionChain, truncatedResolutionObj, hlastT]))
  have hcomm : K.d 1 0 ≫ eCod.hom = eDom.hom ≫ Γ₁.map R.lastMap := by
    dsimp only [K, eDom, eCod, Functor.mapIso_hom, eqToIso]
    change Γ₁.map ((truncatedResolutionChain I (n + 1)).d 1 0) ≫
        Γ₁.map (eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, hlastT])) =
      Γ₁.map (eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, hlastI])) ≫
        Γ₁.map R.lastMap
    rw [← Γ₁.map_comp, ← Γ₁.map_comp]
    congr 1
    have hd : (truncatedResolutionChain I (n + 1)).d 1 0 = truncatedResolutionD I (n + 1) 0 := by
      dsimp only [truncatedResolutionChain]
      exact ChainComplex.of_d _ _ _
    rw [hd]
    dsimp only [truncatedResolutionD]
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    simp only [h1, ↓reduceDIte, Category.assoc]
    have hM : I.cocomplex.toCycles (n + 1 - 1) (n + 1) =
        eqToHom (by simp [hlastI]) ≫ R.lastMap ≫ eqToHom hlastT := hlastM.symm
    rw [hM]
    dsimp only [truncatedResolutionChain]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    simp only [Category.id_comp]
  let eCok : cokernel (K.d 1 0) ≅ cokernel (Γ₁.map R.lastMap) :=
    cokernel.mapIso (K.d 1 0) (Γ₁.map R.lastMap) eDom eCod hcomm
  let eH : K.homology 0 ≅ AddCommGrpCat.of (Sheaf.H A (n + 1)) :=
    e₀ ≪≫ eCok ≪≫ (sheafCohomologyIsoCokernel_arbitrarySite J R).symm
  exact (doldKanPiZeroEquivHomologyZero K).trans eH.addCommGroupIsoToAddEquiv.toEquiv

/-- The chain map `Γ_{yU}(D_n) ⟶ Γ_S(D_n)` induced by a sieve inclusion `S ⊆ yU`. -/
def truncatedResolutionSieveRestriction {C : Type v} [SmallCategory.{v} C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    {U : C} (S : Sieve U) {A : Sheaf J AddCommGrpCat.{v}}
    (I : InjectiveResolution A) (n : ℕ) :
    letI := discretePresheafSectionsFunctor_additive (yoneda.obj U)
    letI := discretePresheafSectionsFunctor_additive S.functor
    (((sheafToPresheaf J AddCommGrpCat.{v} ⋙
        discretePresheafSectionsFunctor (yoneda.obj U)).mapHomologicalComplex _).obj
          (truncatedResolutionChain I n)) ⟶
    (((sheafToPresheaf J AddCommGrpCat.{v} ⋙
        discretePresheafSectionsFunctor S.functor).mapHomologicalComplex _).obj
          (truncatedResolutionChain I n)) :=
  letI := discretePresheafSectionsFunctor_additive (yoneda.obj U)
  letI := discretePresheafSectionsFunctor_additive S.functor
  { f := fun k ↦ discretePresheafSectionsPrecomp (Sieve.functorInclusion S)
      ((truncatedResolutionChain I n).X k).obj
    comm' := fun i j _ ↦ by
      ext s
      apply DiscretePresheafSection.ext
      funext V f
      rfl }

/-- **Covering-sieve descent isomorphism for `DK(Γ_P D_n)` (`#3920#issuecomment-8021472441` §2).**
For any covering sieve `S ∈ J U`, the restriction `Γ_{yU}(D_n) ⟶ Γ_S(D_n)` is an isomorphism of
chain complexes, hence induces an isomorphism of Kan simplicial sets
`doldKanSSet (Γ_{yU} D_n) ≅ doldKanSSet (Γ_S D_n)`. -/
theorem isIso_doldKan_sieve_restriction {C : Type v} [SmallCategory.{v} C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    {U : C} {S : Sieve U} (hS : S ∈ J U) {A : Sheaf J AddCommGrpCat.{v}}
    (I : InjectiveResolution A) (n : ℕ) :
    letI := discretePresheafSectionsFunctor_additive (yoneda.obj U)
    letI := discretePresheafSectionsFunctor_additive S.functor
    IsIso (doldKanSSetMap (truncatedResolutionSieveRestriction J S I n)) := by
  let _ := discretePresheafSectionsFunctor_additive (yoneda.obj U)
  let _ := discretePresheafSectionsFunctor_additive S.functor
  have : ∀ k : ℕ, IsIso ((truncatedResolutionSieveRestriction J S I n).f k) := fun k ↦
    isIso_discretePresheafSectionsPrecomp_of_mem_sieves J hS ((truncatedResolutionChain I n).X k)
  have : IsIso (truncatedResolutionSieveRestriction J S I n) :=
    HomologicalComplex.Hom.isIso_of_components _
  dsimp [doldKanSSetMap]
  infer_instance

end TruncatedResolutionChain

/-! ### Section 4: Path complex `P(T)`, positive-degree-surjective Kan fibrations, and Clause (2) connectivity direction -/

section PathComplexAndConnectivityDirection

universe uA vA

section PathComplex

set_option backward.isDefEq.respectTransparency false

variable {𝒜 : Type uA} [Category.{vA} 𝒜] [Abelian 𝒜]

/-- Degree-`k` object of the contractible path complex `P(T)` (`#3920#issuecomment-8040434721`):
`P(T)_0 = T_1` (identifying `{(x, y) ∈ T_0 ⊕ T_1 : x = d y}` with `T_1` via `y ↦ (d y, y)`), and
`P(T)_k = T_k ⊞ T_{k+1}` for `k ≥ 1`. -/
abbrev pathComplexObj (T : ChainComplex 𝒜 ℕ) (k : ℕ) : 𝒜 :=
  match k with
  | 0 => T.X 1
  | k + 1 => T.X (k + 1) ⊞ T.X (k + 2)

/-- Differential `d_{k+1} : P(T)_{k+1} ⟶ P(T)_k`:
- `d_1(x, y) = x - d_2 y` (matching `(d_1 x, x - d_2 y)` under `y ↦ (d_1 y, y)`),
- `d_{k+2}(x, y) = (d_{k+2} x, x - d_{k+3} y)`. -/
def pathComplexD (T : ChainComplex 𝒜 ℕ) (k : ℕ) :
    pathComplexObj T (k + 1) ⟶ pathComplexObj T k :=
  match k with
  | 0 => biprod.desc (𝟙 (T.X 1)) (-T.d 2 1)
  | k + 1 =>
    biprod.desc (T.d (k + 2) (k + 1) ≫ biprod.inl + biprod.inr)
      (-T.d (k + 3) (k + 2) ≫ biprod.inr)

theorem pathComplexD_comp (T : ChainComplex 𝒜 ℕ) (k : ℕ) :
    pathComplexD T (k + 1) ≫ pathComplexD T k = 0 := by
  cases k with
  | zero =>
    dsimp only [pathComplexD]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Preadditive.add_comp, Category.assoc, biprod.inl_desc,
        biprod.inr_desc, Category.comp_id, add_neg_cancel, comp_zero]
    · rw [biprod.inr_desc_assoc, Preadditive.neg_comp, Category.assoc, biprod.inr_desc,
        Preadditive.comp_neg, neg_neg, HomologicalComplex.d_comp_d, comp_zero]
  | succ k =>
    dsimp only [pathComplexD]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Preadditive.add_comp, Category.assoc, biprod.inl_desc,
        biprod.inr_desc, Preadditive.comp_add, HomologicalComplex.d_comp_d_assoc, zero_comp,
        zero_add, add_neg_cancel, comp_zero]
    · rw [biprod.inr_desc_assoc, Preadditive.neg_comp, Category.assoc, biprod.inr_desc,
        Preadditive.comp_neg, neg_neg, HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]

/-- **Contractible path complex `P(T)` (`#3920#issuecomment-8040434721`).** -/
@[expose]
def pathComplex (T : ChainComplex 𝒜 ℕ) : ChainComplex 𝒜 ℕ :=
  ChainComplex.of (pathComplexObj T) (pathComplexD T) (pathComplexD_comp T)

/-- Canonical chain map `p : P(T) ⟶ T` given by `d_1` in degree `0` and `biprod.fst` in degree
`k ≥ 1`. -/
def pathComplexProj (T : ChainComplex 𝒜 ℕ) : pathComplex T ⟶ T :=
  ChainComplex.ofHom
    (fun k ↦ match k with
      | 0 => T.d 1 0
      | _ + 1 => biprod.fst)
    (fun k ↦ by
      have hd : (pathComplex T).d (k + 1) k = pathComplexD T k := by
        dsimp only [pathComplex]; exact ChainComplex.of_d _ _ _
      rw [hd]
      cases k with
      | zero =>
        change biprod.fst ≫ T.d 1 0 = pathComplexD T 0 ≫ T.d 1 0
        apply biprod.hom_ext'
        · rw [biprod.inl_fst_assoc, pathComplexD, biprod.inl_desc_assoc, Category.id_comp]
        · rw [biprod.inr_fst_assoc, zero_comp, pathComplexD, biprod.inr_desc_assoc,
            Preadditive.neg_comp, HomologicalComplex.d_comp_d, neg_zero]
      | succ k =>
        change biprod.fst ≫ T.d (k + 2) (k + 1) = pathComplexD T (k + 1) ≫ biprod.fst
        apply biprod.hom_ext'
        · rw [biprod.inl_fst_assoc, pathComplexD, biprod.inl_desc_assoc, Preadditive.add_comp,
            Category.assoc, biprod.inl_fst, biprod.inr_fst, Category.comp_id, add_zero]
        · rw [biprod.inr_fst_assoc, zero_comp, pathComplexD, biprod.inr_desc_assoc,
            Preadditive.neg_comp, Category.assoc, biprod.inr_fst, comp_zero, neg_zero])

/-- `pathComplexProj T` is a split epimorphism in every positive degree `k + 1`. -/
def pathComplexProj_splitEpi_succ (T : ChainComplex 𝒜 ℕ) (k : ℕ) :
    SplitEpi ((pathComplexProj T).f (k + 1)) where
  section_ := biprod.inl
  id := biprod.inl_fst

/-- Degree-`i` component `P(T)_i ⟶ P(T)_{i+1}` of the canonical contraction of `pathComplex T`. -/
private def pathComplexContractionStep (T : ChainComplex 𝒜 ℕ) (i : ℕ) :
    (pathComplex T).X i ⟶ (pathComplex T).X (i + 1) :=
  match i with
  | 0 => biprod.inl
  | _ + 1 => biprod.snd ≫ biprod.inl

/-- **Explicit chain contraction `H : Homotopy (𝟙 (pathComplex T)) 0` (`#3920#issuecomment-8040434721`).**
Given by `H_0(y) = (y, 0)` and `H_{k+1}(x, y) = (y, 0)`, satisfying `d H + H d = id` in ALL
degrees including `0`. -/
def pathComplexContraction (T : ChainComplex 𝒜 ℕ) : Homotopy (𝟙 (pathComplex T)) 0 where
  hom i j :=
    if h : i + 1 = j then
      pathComplexContractionStep T i ≫ eqToHom (by rw [h])
    else 0
  zero i j hrel := by
    have hne : i + 1 ≠ j := fun heq ↦ hrel (show (ComplexShape.down ℕ).Rel j i from heq)
    simp [hne]
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp)]
      simp only [Nat.reduceAdd, ↓reduceDIte, eqToHom_refl,
        HomologicalComplex.id_f, HomologicalComplex.zero_f, zero_add, add_zero,
        pathComplexContractionStep]
      have hd0 : (pathComplex T).d 1 0 = pathComplexD T 0 := by
        dsimp only [pathComplex]
        exact ChainComplex.of_d _ _ _
      rw [hd0, Category.comp_id]
      change 𝟙 (T.X 1) = biprod.inl ≫ pathComplexD T 0
      rw [pathComplexD, biprod.inl_desc]
    | succ k =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k by simp),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) by simp)]
      have hd1 : (pathComplex T).d (k + 2) (k + 1) = pathComplexD T (k + 1) := by
        dsimp only [pathComplex]
        exact ChainComplex.of_d _ _ _
      have hd0 : (pathComplex T).d (k + 1) k = pathComplexD T k := by
        dsimp only [pathComplex]
        exact ChainComplex.of_d _ _ _
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, HomologicalComplex.id_f,
        HomologicalComplex.zero_f, add_zero, pathComplexContractionStep]
      rw [hd1, hd0]
      cases k with
      | zero =>
        dsimp only [pathComplex]
        apply biprod.hom_ext'
        · rw [Category.comp_id, Preadditive.comp_add, pathComplexD, biprod.inl_desc_assoc,
            Category.id_comp, ← Category.assoc, biprod.inl_snd_assoc, zero_comp, zero_comp,
            add_zero]
        · rw [Category.comp_id, Preadditive.comp_add, pathComplexD, biprod.inr_desc_assoc,
            Preadditive.neg_comp, ← Category.assoc, biprod.inr_snd_assoc,
            pathComplexD, biprod.inl_desc, neg_add_cancel_left]
      | succ k =>
        dsimp only [pathComplex]
        apply biprod.hom_ext'
        · rw [Category.comp_id, Preadditive.comp_add, pathComplexD, biprod.inl_desc_assoc,
            Preadditive.add_comp, Category.assoc, biprod.inl_snd_assoc, biprod.inr_snd_assoc,
            zero_comp, comp_zero, zero_add, ← Category.assoc,
            biprod.inl_snd_assoc, zero_comp, zero_comp, add_zero]
        · rw [Category.comp_id, Preadditive.comp_add, pathComplexD, biprod.inr_desc_assoc,
            Preadditive.neg_comp, Category.assoc, biprod.inr_snd_assoc,
            ← Category.assoc, biprod.inr_snd_assoc, pathComplexD,
            biprod.inl_desc, neg_add_cancel_left]

/-- Every homology group of `pathComplex T` vanishes. -/
theorem isZero_homology_pathComplex (T : ChainComplex 𝒜 ℕ) (m : ℕ) :
    IsZero ((pathComplex T).homology m) := by
  have h1 : HomologicalComplex.homologyMap (𝟙 (pathComplex T)) m =
      HomologicalComplex.homologyMap (0 : pathComplex T ⟶ pathComplex T) m :=
    (pathComplexContraction T).homologyMap_eq m
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at h1
  exact (Limits.IsZero.iff_id_eq_zero _).2 h1

end PathComplex

/-! #### Positive-degree surjectivity implies Kan fibration after Dold–Kan (`#3920#issuecomment-8040434721`) -/

section PosSurjectiveFibration

universe u

/-- For a chain map `p : K ⟶ L` in `AddCommGrpCat` that is surjective in all positive degrees
`k ≥ 1`, the subcomplex `L'` with `L'_0 = im(p_0)` and `L'_k = L_k` (`k ≥ 1`). -/
private def posSurjImageObj {K L : ChainComplex AddCommGrpCat.{u} ℕ} (p : K ⟶ L) (k : ℕ) :
    AddCommGrpCat.{u} :=
  match k with
  | 0 => AddCommGrpCat.of (AddMonoidHom.range (p.f 0).hom)
  | k + 1 => L.X (k + 1)

private def posSurjImageD {K L : ChainComplex AddCommGrpCat.{u} ℕ} (p : K ⟶ L)
    (hp : ∀ k : ℕ, Function.Surjective (p.f (k + 1))) (k : ℕ) :
    posSurjImageObj p (k + 1) ⟶ posSurjImageObj p k :=
  match k with
  | 0 => AddCommGrpCat.ofHom
    { toFun := fun x ↦ ⟨L.d 1 0 x, by
        obtain ⟨y, rfl⟩ := hp 0 x
        refine ⟨K.d 1 0 y, ?_⟩
        exact ConcreteCategory.congr_hom (p.comm 1 0).symm y⟩
      map_zero' := Subtype.ext (map_zero (L.d 1 0).hom)
      map_add' := fun a b ↦ Subtype.ext (map_add (L.d 1 0).hom a b) }
  | k + 1 => L.d (k + 2) (k + 1)

private def posSurjImage {K L : ChainComplex AddCommGrpCat.{u} ℕ} (p : K ⟶ L)
    (hp : ∀ k : ℕ, Function.Surjective (p.f (k + 1))) : ChainComplex AddCommGrpCat.{u} ℕ :=
  ChainComplex.of (posSurjImageObj p) (posSurjImageD p hp) (fun k ↦ by
    cases k with
    | zero =>
      ext x
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (HomologicalComplex.d_comp_d L 2 1 0) x
    | succ k =>
      exact HomologicalComplex.d_comp_d L (k + 3) (k + 2) (k + 1))

private def posSurjFactor {K L : ChainComplex AddCommGrpCat.{u} ℕ} (p : K ⟶ L)
    (hp : ∀ k : ℕ, Function.Surjective (p.f (k + 1))) : K ⟶ posSurjImage p hp :=
  ChainComplex.ofHom
    (fun k ↦ match k with
      | 0 => AddCommGrpCat.ofHom (p.f 0).hom.rangeRestrict
      | k + 1 => p.f (k + 1))
    (fun k ↦ by
      have hd : (posSurjImage p hp).d (k + 1) k = posSurjImageD p hp k := by
        dsimp only [posSurjImage]; exact ChainComplex.of_d _ _ _
      rw [hd]
      cases k with
      | zero =>
        ext x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (p.comm 1 0) x
      | succ k =>
        change p.f (k + 2) ≫ L.d (k + 2) (k + 1) = K.d (k + 2) (k + 1) ≫ p.f (k + 1)
        exact p.comm (k + 2) (k + 1))

private def posSurjIncl {K L : ChainComplex AddCommGrpCat.{u} ℕ} (p : K ⟶ L)
    (hp : ∀ k : ℕ, Function.Surjective (p.f (k + 1))) : posSurjImage p hp ⟶ L :=
  ChainComplex.ofHom
    (fun k ↦ match k with
      | 0 => AddCommGrpCat.ofHom (AddMonoidHom.range (p.f 0).hom).subtype
      | k + 1 => 𝟙 (L.X (k + 1)))
    (fun k ↦ by
      have hd : (posSurjImage p hp).d (k + 1) k = posSurjImageD p hp k := by
        dsimp only [posSurjImage]; exact ChainComplex.of_d _ _ _
      rw [hd]
      cases k with
      | zero => ext x; rfl
      | succ k =>
        change 𝟙 (L.X (k + 2)) ≫ L.d (k + 2) (k + 1) = L.d (k + 2) (k + 1) ≫ 𝟙 (L.X (k + 1))
        rw [Category.id_comp, Category.comp_id])

private theorem posSurjFactor_comp_incl {K L : ChainComplex AddCommGrpCat.{u} ℕ} (p : K ⟶ L)
    (hp : ∀ k : ℕ, Function.Surjective (p.f (k + 1))) :
    posSurjFactor p hp ≫ posSurjIncl p hp = p := by
  ext k x
  cases k with
  | zero => rfl
  | succ k =>
    change (p.f (k + 1) ≫ 𝟙 (L.X (k + 1))) x = p.f (k + 1) x
    rw [Category.comp_id]

/-- Every degreewise surjective chain map induces a degreewise surjective simplicial abelian group
map under inverse Dold–Kan `Abelian.DoldKan.Γ`. -/
theorem surjective_doldKan_map_of_degreewise_surjective
    {K L : ChainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    (hf : ∀ k : ℕ, Function.Surjective (f.f k)) (n : ℕ) :
    Function.Surjective ((Abelian.DoldKan.Γ.map f).app (op ⦋n⦌)) := by
  have hepi_k : ∀ k : ℕ, Epi (f.f k) := fun k ↦ (AddCommGrpCat.epi_iff_surjective _).2 (hf k)
  have : Epi f := HomologicalComplex.epi_of_epi_f f hepi_k
  have : Epi (Abelian.DoldKan.Γ.map f) := Abelian.DoldKan.equivalence.inverse.map_epi f
  have : Epi ((Abelian.DoldKan.Γ.map f).app (op ⦋n⦌)) := inferInstance
  exact (AddCommGrpCat.epi_iff_surjective _).1 inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- **Positive-degree surjectivity gives a Kan fibration after Dold–Kan (`#3920#issuecomment-8040434721`).**
For any chain map `p : K ⟶ L` in `AddCommGrpCat` that is surjective in every positive degree
`k ≥ 1`, `doldKanSSetMap p` is a Kan fibration. -/
theorem fibration_doldKanSSetMap_of_pos_surjective
    {K L : ChainComplex AddCommGrpCat.{u} ℕ} (p : K ⟶ L)
    (hp : ∀ k : ℕ, Function.Surjective (p.f (k + 1))) :
    HomotopicalAlgebra.Fibration (doldKanSSetMap p) := by
  have hfac : doldKanSSetMap p =
      doldKanSSetMap (posSurjFactor p hp) ≫ doldKanSSetMap (posSurjIncl p hp) := by
    dsimp [doldKanSSetMap]
    rw [← Functor.whiskerRight_comp, ← Functor.map_comp, posSurjFactor_comp_incl]
  rw [hfac]
  have hf1 : HomotopicalAlgebra.Fibration (doldKanSSetMap (posSurjFactor p hp)) := by
    refine fibration_forgetSSet_map_of_surjective (Abelian.DoldKan.Γ.map (posSurjFactor p hp)) ?_
    refine surjective_doldKan_map_of_degreewise_surjective (posSurjFactor p hp) fun k ↦ ?_
    cases k with
    | zero =>
      rintro ⟨y, ⟨x, rfl⟩⟩
      exact ⟨x, Subtype.ext rfl⟩
    | succ k => exact hp k
  have hf2 : HomotopicalAlgebra.Fibration (doldKanSSetMap (posSurjIncl p hp)) := by
    let ι := posSurjIncl p hp
    have hmono_k : ∀ k : ℕ, Mono (ι.f k) := fun k ↦ by
      cases k with
      | zero =>
        rw [AddCommGrpCat.mono_iff_injective]
        exact Subtype.val_injective
      | succ k =>
        change Mono (𝟙 (L.X (k + 1)))
        infer_instance
    have : Mono ι := HomologicalComplex.mono_of_mono_f ι hmono_k
    have : Mono (Abelian.DoldKan.Γ.map ι) := Abelian.DoldKan.equivalence.inverse.map_mono ι
    have : Mono (doldKanSSetMap ι) := by
      have hmono_app : ∀ d, Mono ((Abelian.DoldKan.Γ.map ι).app d) := fun d ↦
        ((evaluation SimplexCategoryᵒᵖ AddCommGrpCat.{u}).obj d).map_mono (Abelian.DoldKan.Γ.map ι)
      have : ∀ d, Mono ((doldKanSSetMap ι).app d) := fun d ↦ by
        rw [mono_iff_injective]
        exact (AddCommGrpCat.mono_iff_injective _).1 (hmono_app d)
      exact NatTrans.mono_of_mono_app _
    have hlift_of_vertex : ∀ (m : ℕ) (b : (doldKanSSet L) _⦋m⦌) (v : ⦋0⦌ ⟶ ⦋m⦌),
        (∃ x₀ : (doldKanSSet (posSurjImage p hp)) _⦋0⦌,
          (doldKanSSetMap ι).app (op ⦋0⦌) x₀ = (doldKanSSet L).map v.op b) →
        ∃ a : (doldKanSSet (posSurjImage p hp)) _⦋m⦌, (doldKanSSetMap ι).app (op ⦋m⦌) a = b := by
      intro m b v ⟨x₀, hx₀⟩
      have : Epi (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) :=
        (SplitEpi.mk v (Subsingleton.elim _ _)).epi
      let e0 : SimplicialObject.Splitting.IndexSet (op ⦋m⦌) :=
        SimplicialObject.Splitting.IndexSet.mk (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)
      let bL : (Abelian.DoldKan.Γ.obj L) _⦋m⦌ := b
      let x₀G : (Abelian.DoldKan.Γ.obj (posSurjImage p hp)) _⦋0⦌ := x₀
      have hx₀' : (Abelian.DoldKan.Γ.map ι).app (op ⦋0⦌) x₀G =
          (Abelian.DoldKan.Γ.obj L).map v.op bL := hx₀
      let b0 : (Abelian.DoldKan.Γ.obj L) _⦋0⦌ := (Abelian.DoldKan.Γ.obj L).map v.op bL
      let c_const : (Abelian.DoldKan.Γ.obj (posSurjImage p hp)) _⦋m⦌ :=
        (Abelian.DoldKan.Γ.obj (posSurjImage p hp)).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op x₀G
      have hc_img : (Abelian.DoldKan.Γ.map ι).app (op ⦋m⦌) c_const =
          (Abelian.DoldKan.Γ.obj L).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op b0 := by
        dsimp only [c_const, b0]
        rw [← hx₀']
        exact ConcreteCategory.congr_hom
          ((Abelian.DoldKan.Γ.map ι).naturality (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op) x₀G
      suffices hzero : ∀ b' : (Abelian.DoldKan.Γ.obj L) _⦋m⦌,
          (Abelian.DoldKan.Γ.obj L).map v.op b' = 0 →
          ∃ a' : (Abelian.DoldKan.Γ.obj (posSurjImage p hp)) _⦋m⦌,
            (Abelian.DoldKan.Γ.map ι).app (op ⦋m⦌) a' = b' by
        obtain ⟨a', ha'⟩ := hzero (bL -
          (Abelian.DoldKan.Γ.obj L).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op b0) (by
          rw [map_sub, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
          have hcomp : v ≫ SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
          rw [hcomp, op_id, CategoryTheory.Functor.map_id]
          exact sub_self _)
        refine ⟨a' + c_const, ?_⟩
        change (Abelian.DoldKan.Γ.map ι).app (op ⦋m⦌) (a' + c_const) = bL
        rw [map_add, ha', hc_img]
        exact sub_add_cancel _ _
      intro b' hb'
      let Q : ChainComplex AddCommGrpCat.{u} ℕ := cokernel ι
      have hQ_pos : ∀ k : ℕ, IsZero (Q.X (k + 1)) := fun k ↦ by
        have : IsIso (ι.f (k + 1)) := by
          change IsIso (𝟙 (L.X (k + 1)))
          infer_instance
        have hπ0 : (cokernel.π ι).f (k + 1) = 0 := by
          rw [← cancel_epi (ι.f (k + 1)), ← HomologicalComplex.comp_f, cokernel.condition,
            HomologicalComplex.zero_f, comp_zero]
        have : Epi ((cokernel.π ι).f (k + 1)) :=
          (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.down ℕ) (k + 1)).map_epi
            (cokernel.π ι)
        exact (Limits.IsZero.iff_id_eq_zero _).2 ((cancel_epi ((cokernel.π ι).f (k + 1))).1
          (by rw [hπ0, zero_comp, zero_comp]))
      have hQ_const : IsIso ((Abelian.DoldKan.Γ.obj Q).map v.op) := by
        let hS := AlgebraicTopology.DoldKan.Γ₀.splitting Q
        have hZero_other : ∀ A : SimplicialObject.Splitting.IndexSet (op ⦋m⦌),
            A ≠ e0 → IsZero (hS.N A.1.unop.len) := by
          intro A hA
          cases hlen : A.1.unop.len with
          | zero =>
            exfalso
            apply hA
            cases A with | mk fst e =>
            cases fst with | op d =>
            have hd : d = ⦋0⦌ := SimplexCategory.ext hlen
            subst hd
            dsimp only [e0, SimplicialObject.Splitting.IndexSet.mk]
            congr 1
            exact Subtype.ext (Subsingleton.elim _ _)
          | succ k => exact hQ_pos k
        let QΓ := AlgebraicTopology.DoldKan.Γ₀.obj Q
        let c0 : QΓ _⦋0⦌ ⟶ QΓ _⦋m⦌ :=
          QΓ.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
        have hcomp1 : c0 ≫ QΓ.map v.op = 𝟙 _ := by
          dsimp only [c0]
          rw [← CategoryTheory.Functor.map_comp, ← op_comp]
          have : v ≫ SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
          rw [this, op_id, CategoryTheory.Functor.map_id]
        have hcomp2 : QΓ.map v.op ≫ c0 = 𝟙 _ := by
          refine (hS.isColimit (op ⦋m⦌)).hom_ext fun ⟨A⟩ ↦ ?_
          by_cases hA : A = e0
          · subst hA
            have h1 : (hS.cofan (op ⦋m⦌)).inj e0 =
                hS.ι 0 ≫ QΓ.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op := rfl
            change (hS.cofan (op ⦋m⦌)).inj e0 ≫ QΓ.map v.op ≫
                QΓ.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op =
              (hS.cofan (op ⦋m⦌)).inj e0 ≫ 𝟙 _
            rw [Category.comp_id, h1, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
              ← op_comp]
            have : v ≫ SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
            rw [this, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
          · exact (hZero_other A hA).eq_of_src _ _
        exact ⟨⟨c0, hcomp2, hcomp1⟩⟩
      have hπ_b' : (Abelian.DoldKan.Γ.map (cokernel.π ι)).app (op ⦋m⦌) b' = 0 := by
        have hnat := ConcreteCategory.congr_hom
          ((Abelian.DoldKan.Γ.map (cokernel.π ι)).naturality v.op) b'
        change (Abelian.DoldKan.Γ.map (cokernel.π ι)).app (op ⦋0⦌)
            ((Abelian.DoldKan.Γ.obj L).map v.op b') =
          (Abelian.DoldKan.Γ.obj Q).map v.op
            ((Abelian.DoldKan.Γ.map (cokernel.π ι)).app (op ⦋m⦌) b') at hnat
        rw [hb', map_zero] at hnat
        exact ((AddCommGrpCat.mono_iff_injective _).1 (inferInstance :
          Mono ((Abelian.DoldKan.Γ.obj Q).map v.op))) (hnat.symm.trans (map_zero _).symm)
      have hsc : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).Exact :=
        ShortComplex.exact_cokernel ι
      have hscΓ1 : ((ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).map
          Abelian.DoldKan.equivalence.inverse).Exact :=
        hsc.map Abelian.DoldKan.equivalence.inverse
      have hscΓ : (((ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).map
          Abelian.DoldKan.equivalence.inverse).map
          ((evaluation SimplexCategoryᵒᵖ AddCommGrpCat.{u}).obj (op ⦋m⦌))).Exact :=
        hscΓ1.map ((evaluation SimplexCategoryᵒᵖ AddCommGrpCat.{u}).obj (op ⦋m⦌))
      exact (ShortComplex.ab_exact_iff _).1 hscΓ b' hπ_b'
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro A B k hk
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hk
    obtain ⟨m, ⟨i⟩⟩ := hk
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 2), j ≠ i :=
      if h : i = 0 then ⟨1, by intro h1; subst h; exact Fin.zero_ne_one h1.symm⟩
      else ⟨0, Ne.symm h⟩
    let v : ⦋0⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ 0 ≫ SimplexCategory.δ j
    let v_horn : (Δ[0] : SSet.{u}) ⟶ (Λ[m + 1, i] : SSet.{u}) :=
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ≫ SSet.horn.ι i j hj
    have hv_eq : v_horn ≫ Λ[m + 1, i].ι = SSet.stdSimplex.map v := by
      dsimp only [v_horn, v]
      rw [Category.assoc, SSet.horn.ι_ι]
      exact (CategoryTheory.Functor.map_comp SSet.stdSimplex.{u} _ _).symm
    have hx₀ : (doldKanSSetMap ι).app (op ⦋0⦌) (SSet.yonedaEquiv (v_horn ≫ t)) =
        (doldKanSSet L).map v.op (SSet.yonedaEquiv b) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, ← Category.assoc, hv_eq,
        ← SSet.yonedaEquiv_naturality]
    obtain ⟨a, ha⟩ := hlift_of_vertex (m + 1) (SSet.yonedaEquiv b) v
      ⟨SSet.yonedaEquiv (v_horn ≫ t), hx₀⟩
    refine ⟨⟨{
      l := SSet.yonedaEquiv.symm a
      fac_left := by
        apply (cancel_mono (doldKanSSetMap ι)).1
        rw [Category.assoc, sq.w]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha]
      fac_right := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha] }⟩⟩
  rw [SSet.modelCategoryQuillen.fibration_iff] at hf1 hf2 ⊢
  intro A B k hk
  have : HasLiftingProperty k (doldKanSSetMap (posSurjFactor p hp)) := hf1 k hk
  have : HasLiftingProperty k (doldKanSSetMap (posSurjIncl p hp)) := hf2 k hk
  infer_instance

/-- `doldKanSSetMap (pathComplexProj T)` is always a Kan fibration (`#3920#issuecomment-8040434721`). -/
theorem fibration_doldKanSSetMap_pathComplexProj (T : ChainComplex AddCommGrpCat.{u} ℕ) :
    HomotopicalAlgebra.Fibration (doldKanSSetMap (pathComplexProj T)) :=
  fibration_doldKanSSetMap_of_pos_surjective (pathComplexProj T) fun k ↦
    (AddCommGrpCat.epi_iff_surjective _).1
      (pathComplexProj_splitEpi_succ T k).epi

end PosSurjectiveFibration

/-! #### Clause (2) connectivity direction and the `K(ℤ/2, 1)` counterexample (`#3920#issuecomment-8021637646`) -/

section ConnectivityDirection

universe u

/-- Eilenberg–MacLane Kan complex `K(M, n) := forget (DK(M[n]))` for an abelian group `M`
and degree `n : ℕ`. -/
abbrev emKanSpace (M : AddCommGrpCat.{u}) (n : ℕ) : KanCat.{u} :=
  letI : (doldKanSSet (singleChainObj M n)).KanComplex := kanComplex_doldKanSSet _
  KanCat.of (doldKanSSet (singleChainObj M n))

/-- The canonical zero basepoint `* ⟶ K(M, n)` of `emKanSpace M n`. -/
def emKanBasepoint (M : AddCommGrpCat.{u}) (n : ℕ) :
    onePointSpace.{u} ⟶ emKanSpace M n :=
  ObjectProperty.homMk (SSet.const (0 : (doldKanSSet (singleChainObj M n)) _⦋0⦌))

/-- `K(M, n)` is `n`-truncated in `spaces`. -/
theorem isTruncatedObject_emKanSpace (M : AddCommGrpCat.{u}) (n : ℕ) :
    IsTruncatedObject (n : ℤ) (spaces.ofKan (emKanSpace M n)) := by
  let _ : (doldKanSSet (singleChainObj M n)).KanComplex := kanComplex_doldKanSSet _
  rw [isTruncatedObject_spaces_iff]
  refine isHomotopyTruncated_doldKanSSet_of_vanishing_homology _ n fun m hm ↦ ?_
  exact isZero_homology_of_isZero_X _ m
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n M m (by omega))

/-- `K(M, n)` is `n`-connective in `spaces` (the map `K(M, n) ⟶ *` is `n`-connective). -/
theorem isNConnectiveObject_emKanSpace (M : AddCommGrpCat.{u}) (n : ℕ) :
    IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ))
      (spaces.ofKan (emKanSpace M n)) := by
  let _ : (doldKanSSet (singleChainObj M n)).KanComplex := kanComplex_doldKanSSet _
  refine isNConnectiveObject_doldKanSSet_of_vanishing_below _ n fun m hm ↦ ?_
  exact isZero_homology_of_isZero_X _ m
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n M m (by omega))

/-- The zero basepoint `p : * ⟶ K(M, n)` is an Eilenberg–MacLane object of degree `n` in `spaces`
in the Book's exact `IsEilenbergMacLaneObject` sense. -/
theorem isEilenbergMacLaneObject_emKanSpace (M : AddCommGrpCat.{u}) (n : ℕ) :
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (spacesEdgeOfHom (emKanBasepoint M n))) := by
  rw [isEilenbergMacLaneObject_arrowVertexOfEdge_iff]
  exact ⟨isFinal_onePointSpace, isTruncatedObject_emKanSpace M n,
    isNConnectiveObject_emKanSpace M n⟩

/-- `π_{n+1}(K(M, n + 1), 0) ≃* Multiplicative M`. -/
def emKanSpaceHomotopyGroupMulEquiv (M : AddCommGrpCat.{u}) (n : ℕ) :
    letI : (doldKanSSet (singleChainObj M (n + 1))).KanComplex := kanComplex_doldKanSSet _
    SimplicialHomotopyGroup (emKanSpace M (n + 1)).obj (n + 1)
      (0 : (doldKanSSet (singleChainObj M (n + 1))) _⦋0⦌) ≃* Multiplicative M := by
  letI : (doldKanSSet (singleChainObj M (n + 1))).KanComplex := kanComplex_doldKanSSet _
  let eH : (singleChainObj M (n + 1)).homology (n + 1) ≅ M :=
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) (n + 1) M
  exact (doldKanHomotopyGroupMulEquivHomology (singleChainObj M (n + 1)) n).trans
    eH.addCommGroupIsoToAddEquiv.toMultiplicative

set_option backward.isDefEq.respectTransparency false in
/-- **Clause (2) connectivity-direction counterexample (`#3920#issuecomment-8021637646`).**
For any nontrivial abelian group `M` (for instance `M = ZMod 2`), `p : * ⟶ K(M, 1)` is an
Eilenberg–MacLane object of degree `1` (`isEilenbergMacLaneObject_emKanSpace M 1`), yet the
basepoint morphism `p` itself is **not** `1`-connective in `spaces`! (Its homotopy fibre over `*`
is the discrete space `M`, which has `|M| ≥ 2` components.) -/
theorem not_isNConnective_one_emKanBasepoint (M : AddCommGrpCat.{u}) [Nontrivial M] :
    ¬ IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (emKanBasepoint M 1)) := by
  intro hconn
  let T := singleChainObj M 1
  let PT := pathComplex T
  let _ : (doldKanSSet T).KanComplex := kanComplex_doldKanSSet T
  let _ : (doldKanSSet PT).KanComplex := kanComplex_doldKanSSet PT
  let P_kan : KanCat.{u} := KanCat.of (doldKanSSet PT)
  let q : P_kan ⟶ emKanSpace M 1 := ObjectProperty.homMk (doldKanSSetMap (pathComplexProj T))
  let a : onePointSpace.{u} ⟶ P_kan :=
    ObjectProperty.homMk (SSet.const (0 : (doldKanSSet PT) _⦋0⦌))
  have hsq : emKanBasepoint M 1 = a ≫ q := by
    apply ObjectProperty.hom_ext
    ext ⟨⟨d⟩⟩ _
    change (Abelian.DoldKan.Γ.obj T).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op 0 =
      (Abelian.DoldKan.Γ.map (pathComplexProj T)).app (op ⦋d⦌)
        ((Abelian.DoldKan.Γ.obj PT).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op 0)
    rw [map_zero, map_zero, map_zero]
  have hPT_contr : IsHomotopyTruncated (-2 : ℤ) (doldKanSSet PT) :=
    isHomotopyTruncated_neg_two_doldKanSSet_of_acyclic PT (isZero_homology_pathComplex T)
  have ha_weq : simplicialGeometricWeakEquivalences a.hom := by
    have hPT_final : IsFinal spaces.{u} (spaces.ofKan P_kan) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_spaces_iff (-2) _).2 hPT_contr)
    have hiso : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom a)) := by
      let t1 : IsTerminal (SSet.HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) :=
        (((isTruncatedObject_neg_two_iff_isHFinal _).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace)).isTerminal_homotopyCategory).some
      let t2 : IsTerminal (SSet.HomotopyCategory.mk (spaces.ofKan P_kan)) :=
        (((isTruncatedObject_neg_two_iff_isHFinal _).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2 hPT_final)).isTerminal_homotopyCategory).some
      have heq : SSet.HomotopyCategory.homMk (spacesEdgeOfHom a) = (t1.uniqueUpToIso t2).hom :=
        t2.hom_ext _ _
      rw [heq]
      infer_instance
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_isIso_homMk a hiso)
  have hid_weq : simplicialGeometricWeakEquivalences (𝟙 (emKanSpace M 1) : emKanSpace M 1 ⟶ emKanSpace M 1).hom := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    rw [ObjectProperty.FullSubcategory.id_hom]
    infer_instance
  have hq_conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom q) :=
    (isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences a (𝟙 (emKanSpace M 1))
      (by rw [Category.comp_id, hsq]) ha_weq hid_weq _).1 hconn
  have : HomotopicalAlgebra.Fibration q.hom := fibration_doldKanSSetMap_pathComplexProj T
  have hrlp : HasLiftingProperty (SSet.boundary.{u} 1).ι q.hom :=
    (isNConnective_spacesEdgeOfHom_iff q _).1 hq_conn 1 le_rfl
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let eM : PT.X 0 ≅ M := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 M
  let e0 : (Abelian.DoldKan.Γ.obj PT) _⦋0⦌ ≅ PT.X 0 :=
    (asIso (⊤ : Subobject ((Abelian.DoldKan.Γ.obj PT) _⦋0⦌)).arrow).symm ≪≫
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).mapIso
        (Abelian.DoldKan.equivalence.counitIso.app PT)
  let v₁ : (doldKanSSet PT) _⦋0⦌ := e0.inv (eM.inv m)
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    apply hm
    have h1 : eM.hom (e0.hom v₁) = eM.hom (e0.hom 0) := congrArg (fun z ↦ eM.hom (e0.hom z)) h0
    dsimp only [v₁] at h1
    have he0 : e0.hom (e0.inv (eM.inv m)) = eM.inv m := ConcreteCategory.congr_hom e0.inv_hom_id _
    have heM : eM.hom (eM.inv m) = m := ConcreteCategory.congr_hom eM.inv_hom_id _
    rw [he0, heM, map_zero, map_zero] at h1
    exact h1
  have hq_v₁ : q.hom.app (op ⦋0⦌) v₁ = 0 := by
    have hT0 : IsZero (T.X 0) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 M 0 (by decide)
    let e0T : (Abelian.DoldKan.Γ.obj T) _⦋0⦌ ≅ T.X 0 :=
      (asIso (⊤ : Subobject ((Abelian.DoldKan.Γ.obj T) _⦋0⦌)).arrow).symm ≪≫
        (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).mapIso
          (Abelian.DoldKan.equivalence.counitIso.app T)
    have hDK0 : IsZero ((Abelian.DoldKan.Γ.obj T) _⦋0⦌) := hT0.of_iso e0T
    have hsub : Subsingleton ((Abelian.DoldKan.Γ.obj T) _⦋0⦌) :=
      AddCommGrpCat.subsingleton_of_isZero hDK0
    exact hsub.elim _ _
  have hconst_of_mem_bdry : ∀ {d : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj d),
      x ∈ (SSet.boundary.{u} 1).obj d →
      ∀ i : Fin (d.unop.len + 1),
        (SSet.stdSimplex.objEquiv x).toOrderHom i =
          (SSet.stdSimplex.objEquiv x).toOrderHom 0 := by
    intro d x hx i
    simp only [SSet.boundary_eq_iSup, SSet.stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
      Set.mem_iUnion, SSet.Subcomplex.mem_ofSimplex_obj_iff] at hx
    obtain ⟨j, f, rfl⟩ := hx
    have hf : SSet.stdSimplex.objEquiv
        ((Δ[1] : SSet.{u}).map f.op (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))) =
        f ≫ SimplexCategory.δ j := rfl
    rw [hf]
    have hfi : f.toOrderHom i = f.toOrderHom 0 := Fin.ext (by
      have hi : (f.toOrderHom i).val < 1 := (f.toOrderHom i).isLt
      have h0 : (f.toOrderHom 0).val < 1 := (f.toOrderHom 0).isLt
      omega)
    fin_cases j <;> simp [SimplexCategory.δ, hfi]
  let g : (∂Δ[1] : SSet.{u}) ⟶ doldKanSSet PT :=
    { app := fun d ↦ TypeCat.ofHom fun (x : (∂Δ[1] : SSet.{u}).obj d) ↦
        if (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then
          (doldKanSSet PT).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (0 : (doldKanSSet PT) _⦋0⦌)
        else
          (doldKanSSet PT).map (SimplexCategory.const d.unop ⦋0⦌ 0).op v₁
      naturality := fun {d₁ d₂} f ↦ by
        ext x
        have hconst := hconst_of_mem_bdry x.1 x.2 (f.unop.toOrderHom 0)
        have hval : (SSet.stdSimplex.objEquiv (((∂Δ[1] : SSet.{u}).map f x).1)).toOrderHom 0 =
            (SSet.stdSimplex.objEquiv x.1).toOrderHom (f.unop.toOrderHom 0) := rfl
        change (if (SSet.stdSimplex.objEquiv (((∂Δ[1] : SSet.{u}).map f x).1)).toOrderHom 0 = 0
            then _ else _) = (doldKanSSet PT).map f (if _ then _ else _)
        rw [hval, hconst]
        split_ifs <;>
        · rw [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← Quiver.Hom.op_unop f,
            ← op_comp]
          congr 2 }
  have hg0 : SSet.boundary.ι (0 : Fin 2) ≫ g = SSet.const v₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have h0 : (SSet.stdSimplex.objEquiv (((SSet.boundary.ι (0 : Fin 2) :
        Δ[0] ⟶ (∂Δ[1] : SSet.{u})).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).1)).toOrderHom 0 = 1 := rfl
    change (if (SSet.stdSimplex.objEquiv (((SSet.boundary.ι (0 : Fin 2) :
        Δ[0] ⟶ (∂Δ[1] : SSet.{u})).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).1)).toOrderHom 0 = 0
        then (doldKanSSet PT).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (0 : (doldKanSSet PT) _⦋0⦌)
        else (doldKanSSet PT).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v₁) = v₁
    rw [h0]
    simp only [Fin.one_eq_zero_iff]
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [this, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hg1 : SSet.boundary.ι (1 : Fin 2) ≫ g = SSet.const (0 : (doldKanSSet PT) _⦋0⦌) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have h1 : (SSet.stdSimplex.objEquiv (((SSet.boundary.ι (1 : Fin 2) :
        Δ[0] ⟶ (∂Δ[1] : SSet.{u})).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).1)).toOrderHom 0 = 0 := rfl
    change (if (SSet.stdSimplex.objEquiv (((SSet.boundary.ι (1 : Fin 2) :
        Δ[0] ⟶ (∂Δ[1] : SSet.{u})).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).1)).toOrderHom 0 = 0
        then (doldKanSSet PT).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (0 : (doldKanSSet PT) _⦋0⦌)
        else (doldKanSSet PT).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v₁) = 0
    rw [h1]
    simp only [↓reduceIte]
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [this, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hsq_lift : CommSq g (SSet.boundary.{u} 1).ι q.hom
      (SSet.const (0 : (doldKanSSet T) _⦋0⦌)) := by
    constructor
    refine SSet.boundary.hom_ext fun j ↦ ?_
    rw [← Category.assoc, ← Category.assoc, SSet.boundary.ι_ι, SSet.comp_const]
    fin_cases j
    · change (SSet.boundary.ι (0 : Fin 2) ≫ g) ≫ q.hom = _
      rw [hg0, SSet.const_comp, hq_v₁]
    · change (SSet.boundary.ι (1 : Fin 2) ≫ g) ≫ q.hom = _
      rw [hg1, SSet.const_comp]
      have h0 : q.hom.app (op ⦋0⦌) (0 : (doldKanSSet PT) _⦋0⦌) = 0 :=
        map_zero ((Abelian.DoldKan.Γ.map (pathComplexProj T)).app (op ⦋0⦌)).hom
      rw [h0]
  obtain ⟨⟨l, hl_left, hl_right⟩⟩ := hrlp.sq_hasLift hsq_lift
  let w : (Abelian.DoldKan.Γ.obj PT) _⦋1⦌ := SSet.yonedaEquiv l
  have hw_d1 : (Abelian.DoldKan.Γ.obj PT).δ (1 : Fin 2) w = 0 := by
    have h := congrArg SSet.yonedaEquiv (congrArg (SSet.boundary.ι (1 : Fin 2) ≫ ·) hl_left)
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp, hg1] at h
    exact h.trans (yonedaEquiv_const_zero _ 0)
  have hw_d0 : (Abelian.DoldKan.Γ.obj PT).δ (0 : Fin 2) w = v₁ := by
    have h := congrArg SSet.yonedaEquiv (congrArg (SSet.boundary.ι (0 : Fin 2) ≫ ·) hl_left)
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp, hg0,
      SSet.yonedaEquiv_const] at h
    exact h
  have hw_q : (Abelian.DoldKan.Γ.map (pathComplexProj T)).app (op ⦋1⦌) w = 0 := by
    have h := congrArg SSet.yonedaEquiv hl_right
    rw [SSet.yonedaEquiv_comp] at h
    exact h.trans (yonedaEquiv_const_zero _ 1)
  have hT2 : IsZero (T.X 2) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 M 2 (by decide)
  have hp1_iso : IsIso ((pathComplexProj T).f 1) := by
    have : Mono ((pathComplexProj T).f 1) := by
      change Mono (biprod.fst : T.X 1 ⊞ T.X 2 ⟶ T.X 1)
      exact ⟨fun {Z} f g hfg ↦ biprod.hom_ext f g hfg (hT2.eq_of_tgt _ _)⟩
    have : Epi ((pathComplexProj T).f 1) := (pathComplexProj_splitEpi_succ T 0).epi
    exact isIso_of_mono_of_epi _
  let wN : mooreNormalized (Abelian.DoldKan.Γ.obj PT) 1 := ⟨w, fun i ↦ by fin_cases i; exact hw_d1⟩
  have hwN_zero : ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).map
      (Abelian.DoldKan.Γ.map (pathComplexProj T))).f 1 ((mooreNormalizedIso _ 1).hom wN) = 0 := by
    let S_T := AlgebraicTopology.NormalizedMooreComplex.objX (Abelian.DoldKan.Γ.obj T) 1
    let S_PT := AlgebraicTopology.NormalizedMooreComplex.objX (Abelian.DoldKan.Γ.obj PT) 1
    apply (AddCommGrpCat.mono_iff_injective S_T.arrow).1 inferInstance
    have hnat : ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).map
        (Abelian.DoldKan.Γ.map (pathComplexProj T))).f 1 ≫ S_T.arrow =
        S_PT.arrow ≫ (Abelian.DoldKan.Γ.map (pathComplexProj T)).app (op ⦋1⦌) := by
      dsimp only [AlgebraicTopology.normalizedMooreComplex, S_T, S_PT]
      rw [AlgebraicTopology.NormalizedMooreComplex.map_f]
      exact Subobject.factorThru_arrow _ _ _
    have h1 := ConcreteCategory.congr_hom
      (congrArg ((mooreNormalizedIso _ 1).hom ≫ ·) hnat) wN
    rw [← Category.assoc, mooreNormalizedIso_hom_arrow_assoc] at h1
    exact h1.trans (hw_q.trans (map_zero S_T.arrow.hom).symm)
  have hNp_iso : IsIso (((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).map
      (Abelian.DoldKan.Γ.map (pathComplexProj T))).f 1) := by
    have hnat := Abelian.DoldKan.equivalence.counitIso.hom.naturality (pathComplexProj T)
    have hnat1 : ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).map
        (Abelian.DoldKan.Γ.map (pathComplexProj T))).f 1 ≫
        (Abelian.DoldKan.equivalence.counitIso.app T).hom.f 1 =
        (Abelian.DoldKan.equivalence.counitIso.app PT).hom.f 1 ≫ (pathComplexProj T).f 1 :=
      congrArg (fun φ : ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).obj
        (Abelian.DoldKan.Γ.obj PT) ⟶ T) ↦ φ.f 1) hnat
    have hEq : ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).map
        (Abelian.DoldKan.Γ.map (pathComplexProj T))).f 1 =
        (Abelian.DoldKan.equivalence.counitIso.app PT).hom.f 1 ≫
          (pathComplexProj T).f 1 ≫
          (Abelian.DoldKan.equivalence.counitIso.app T).inv.f 1 := by
      have hinv : (Abelian.DoldKan.equivalence.counitIso.app T).hom.f 1 ≫
          (Abelian.DoldKan.equivalence.counitIso.app T).inv.f 1 =
          𝟙 (((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).obj
            (Abelian.DoldKan.Γ.obj T)).X 1) := by
        rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
        rfl
      rw [← Category.assoc, ← hnat1, Category.assoc, hinv, Category.comp_id]
    have : IsIso ((pathComplexProj T).f 1) := hp1_iso
    have : IsIso ((Abelian.DoldKan.equivalence.counitIso.app PT).hom.f 1) :=
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.down ℕ) 1).map_isIso
        (Abelian.DoldKan.equivalence.counitIso.app PT).hom
    have : IsIso ((Abelian.DoldKan.equivalence.counitIso.app T).inv.f 1) :=
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.down ℕ) 1).map_isIso
        (Abelian.DoldKan.equivalence.counitIso.app T).inv
    rw [hEq]
    infer_instance
  have hwN0 : wN = 0 := by
    apply (AddCommGrpCat.mono_iff_injective ((mooreNormalizedIso _ 1).hom ≫
      ((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat.{u}).map
        (Abelian.DoldKan.Γ.map (pathComplexProj T))).f 1)).1 inferInstance
    rw [map_zero]
    exact hwN_zero
  have hw0 : w = 0 := congrArg Subtype.val hwN0
  rw [hw0, map_zero] at hw_d0
  exact hv₁_ne hw_d0.symm

/-- **Positive Clause (2) connectivity direction criterion in any `∞`-topos (`#3920#issuecomment-8021637646`).**
In an `∞`-topos `X`, a pointed object `p : t ⟶ F` (`IsFinal X t`) with `(n - 1)`-truncation
`τ : F ⟶ s` is an Eilenberg–MacLane object of degree `n` if and only if `F` is `n`-truncated and
its `(n - 1)`-truncation `s` is a final object (testing connectivity on `F ⟶ 1`, not on `p`). -/
theorem isEilenbergMacLaneObject_iff_truncation_isFinal {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ} {t F s : X _⦋0⦌} (ht : IsFinal X t)
    (p : Edge t F) {τ : Edge F s}
    (hτ : HigherToposTheory.IsLocalizationMorphism
      (truncatedObjectProperty ((n : ℤ) - 1) X) (SSet.yonedaEquiv.symm τ.edge)) :
    IsEilenbergMacLaneObject n (arrowVertexOfEdge p) ↔
      IsTruncatedObject (n : ℤ) F ∧ IsFinal X s := by
  rw [isEilenbergMacLaneObject_arrowVertexOfEdge_iff]
  obtain ⟨f, hf₁, hf₀⟩ := ht.exists_hom F
  have hconn : IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) F ↔ IsFinal X s := by
    rw [isNConnectiveObject_iff ht (Edge.mk f hf₁ hf₀)]
    have hdeg : ((n : WithTop ℕ) : WithBot (WithTop ℕ)) = connectivityDegreeOfInt (n : ℤ) :=
      (connectivityDegreeOfInt_natCast n).symm
    rw [hdeg]
    exact hX.isNConnective_iff_isFinal_of_isLocalizationMorphism (by omega) ht (Edge.mk f hf₁ hf₀) hτ
  exact ⟨fun ⟨_, htr, hc⟩ ↦ ⟨htr, hconn.1 hc⟩, fun ⟨htr, hs⟩ ↦ ⟨ht, htr, hconn.2 hs⟩⟩

end ConnectivityDirection

end PathComplexAndConnectivityDirection

/-! ### Section 5: Horseshoe connecting chain map, strict path-pullback fibre, and `B(C₂)` moving test (`#3920#issuecomment-8040434721`) -/

section HorseshoeConnectingMapAndBC2MovingTest

section Horseshoe

set_option backward.isDefEq.respectTransparency false

universe uA vA

variable {𝒜 : Type uA} [Category.{vA} 𝒜] [Abelian 𝒜]

/-- Degreewise-split horseshoe resolution data (`#3920#issuecomment-8040434721`) for injective
resolutions `I_A : InjectiveResolution A` and `I_C : InjectiveResolution C`: a twist family
`t j : I_C^j ⟶ I_A^{j+1}` satisfying `t j ≫ d_A^{j+1} + d_C^j ≫ t (j + 1) = 0`. -/
structure HorseshoeData {A C : 𝒜} (I_A : InjectiveResolution A) (I_C : InjectiveResolution C) where
  /-- Twist morphism `t^j : I_C^j ⟶ I_A^{j+1}` in the horseshoe differential
  `d_B^j(a, c) = (d_A^j a + t^j c, d_C^j c)`. -/
  t : ∀ j : ℕ, I_C.cocomplex.X j ⟶ I_A.cocomplex.X (j + 1)
  /-- Cocycle condition ensuring `d_B^{j+1} ∘ d_B^j = 0`. -/
  t_comp : ∀ j : ℕ,
    t j ≫ I_A.cocomplex.d (j + 1) (j + 2) + I_C.cocomplex.d j (j + 1) ≫ t (j + 1) = 0

namespace HorseshoeData

variable {A C : 𝒜} {I_A : InjectiveResolution A} {I_C : InjectiveResolution C}
  (H : HorseshoeData I_A I_C)

/-- Helper sign `(-1)^k` as a `ℤ` scalar. -/
private def altSign (k : ℕ) : ℤ := if Even k then 1 else -1

private theorem altSign_zero : altSign 0 = 1 := rfl

private theorem altSign_succ (k : ℕ) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : Even k
  · have h' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
    simp [h, h']
  · have h' : Even (k + 1) := by rw [Nat.even_add_one]; exact h
    simp [h, h']

private theorem altSign_mul_self (k : ℕ) : altSign k * altSign k = 1 := by
  unfold altSign
  split_ifs <;> norm_num

/-- The horseshoe cochain complex `I_B^j = I_A^j ⊞ I_C^j` with differential
`d_B^j(a, c) = (d_A^j a + t^j c, d_C^j c)`. -/
@[expose]
def cocomplex : CochainComplex 𝒜 ℕ :=
  CochainComplex.of
    (fun j ↦ I_A.cocomplex.X j ⊞ I_C.cocomplex.X j)
    (fun j ↦ biprod.desc
      (I_A.cocomplex.d j (j + 1) ≫ biprod.inl)
      (H.t j ≫ biprod.inl + I_C.cocomplex.d j (j + 1) ≫ biprod.inr))
    (fun j ↦ by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.inl_desc,
          HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
      · rw [biprod.inr_desc_assoc, Preadditive.add_comp, Category.assoc, Category.assoc,
          biprod.inl_desc, biprod.inr_desc, Preadditive.comp_add,
          HomologicalComplex.d_comp_d_assoc, zero_comp, add_zero, comp_zero,
          ← Category.assoc (H.t j), ← Category.assoc (I_C.cocomplex.d j (j + 1)),
          ← Preadditive.add_comp]
        have htc : H.t j ≫ I_A.cocomplex.d (j + 1) (j + 1 + 1) +
            I_C.cocomplex.d j (j + 1) ≫ H.t (j + 1) = 0 := H.t_comp j
        rw [htc, zero_comp])

@[simp]
theorem cocomplex_X (j : ℕ) :
    H.cocomplex.X j = (I_A.cocomplex.X j ⊞ I_C.cocomplex.X j) := rfl

@[simp]
theorem cocomplex_d (j : ℕ) :
    H.cocomplex.d j (j + 1) =
      biprod.desc (I_A.cocomplex.d j (j + 1) ≫ biprod.inl)
        (H.t j ≫ biprod.inl + I_C.cocomplex.d j (j + 1) ≫ biprod.inr) := by
  dsimp only [cocomplex]; exact CochainComplex.of_d _ _ _

/-- Truncated horseshoe chain complex `D_n(I_B)` associated to `H.cocomplex`:
`D_0 = Z^n(H.cocomplex)`, `D_k = I_A^{n - k} ⊞ I_C^{n - k}` for `1 ≤ k ≤ n`, `D_k = 0` for `k > n`. -/
abbrev truncObj (n k : ℕ) : 𝒜 :=
  match k with
  | 0 => H.cocomplex.cycles n
  | k + 1 => if k + 1 ≤ n then H.cocomplex.X (n - (k + 1)) else 0

/-- Differential of `H.truncChain n`. -/
def truncD (n k : ℕ) : H.truncObj n (k + 1) ⟶ H.truncObj n k :=
  match k with
  | 0 =>
    if hn : 1 ≤ n then
      eqToHom (by simp [truncObj, hn]) ≫ H.cocomplex.toCycles (n - 1) n
    else 0
  | k + 1 =>
    if hle : k + 2 ≤ n then
      have hk : k + 1 ≤ n := by omega
      eqToHom (by simp [truncObj, hle]) ≫
        H.cocomplex.d (n - (k + 2)) (n - (k + 1)) ≫
        eqToHom (by simp [truncObj, hk])
    else 0

theorem truncD_comp (n k : ℕ) : H.truncD n (k + 1) ≫ H.truncD n k = 0 := by
  cases k with
  | zero =>
    dsimp only [truncD]
    split_ifs with hle hn
    · have hcomp : H.cocomplex.d (n - 2) (n - 1) ≫ H.cocomplex.toCycles (n - 1) n = 0 := by
        rw [← cancel_mono (H.cocomplex.iCycles n), Category.assoc, HomologicalComplex.toCycles_i,
          HomologicalComplex.d_comp_d, zero_comp]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hcomp, comp_zero]
    · omega
    · rw [zero_comp]
    · rw [zero_comp]
  | succ k =>
    dsimp only [truncD]
    split_ifs with hle1 hle2
    · have hcomp : H.cocomplex.d (n - (k + 3)) (n - (k + 2)) ≫
          H.cocomplex.d (n - (k + 2)) (n - (k + 1)) = 0 :=
        HomologicalComplex.d_comp_d H.cocomplex _ _ _
      rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        reassoc_of% hcomp, zero_comp, comp_zero]
    · omega
    · rw [zero_comp]
    · rw [zero_comp]

/-- The truncated horseshoe chain complex `D_n(I_B)`. -/
@[expose]
def truncChain (n : ℕ) : ChainComplex 𝒜 ℕ :=
  ChainComplex.of (H.truncObj n) (H.truncD n) (H.truncD_comp n)

@[simp]
theorem truncChain_X (n k : ℕ) :
    (H.truncChain n).X k = H.truncObj n k := rfl

@[simp]
theorem truncChain_d (n k : ℕ) :
    (H.truncChain n).d (k + 1) k = H.truncD n k := by
  dsimp only [truncChain]; exact ChainComplex.of_d _ _ _

/-- Projection cochain map `H.cocomplex ⟶ I_C.cocomplex` given by `biprod.snd`. -/
def cocomplexProj : H.cocomplex ⟶ I_C.cocomplex :=
  CochainComplex.ofHom (fun _ ↦ biprod.snd) (fun j ↦ by
    have hd : H.cocomplex.d j (j + 1) =
        biprod.desc (I_A.cocomplex.d j (j + 1) ≫ biprod.inl)
          (H.t j ≫ biprod.inl + I_C.cocomplex.d j (j + 1) ≫ biprod.inr) := by
      dsimp only [cocomplex]; exact CochainComplex.of_d _ _ _
    rw [hd]
    apply biprod.hom_ext'
    · rw [biprod.inl_snd_assoc, zero_comp, biprod.inl_desc_assoc, Category.assoc,
        biprod.inl_snd, comp_zero]
    · rw [biprod.inr_snd_assoc, biprod.inr_desc_assoc, Preadditive.add_comp,
        Category.assoc, Category.assoc, biprod.inl_snd, biprod.inr_snd, comp_zero, Category.comp_id,
        zero_add])

/-- Projection chain map `H.truncChain (n + 1) ⟶ D_{n+1}(C)`. -/
def truncProj (n : ℕ) : H.truncChain (n + 1) ⟶ truncatedResolutionChain I_C (n + 1) :=
  ChainComplex.ofHom
    (fun k ↦ match k with
      | 0 => HomologicalComplex.cyclesMap H.cocomplexProj (n + 1)
      | k + 1 =>
        if h : k + 1 ≤ n + 1 then
          eqToHom (by simp [cocomplex, truncChain, truncObj, h]) ≫
            (biprod.snd : I_A.cocomplex.X (n + 1 - (k + 1)) ⊞ I_C.cocomplex.X (n + 1 - (k + 1)) ⟶
              I_C.cocomplex.X (n + 1 - (k + 1))) ≫
            eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, h])
        else 0)
    (fun k ↦ by
      have hdH : (H.truncChain (n + 1)).d (k + 1) k = H.truncD (n + 1) k := by
        dsimp only [truncChain]; exact ChainComplex.of_d _ _ _
      have hdC : (truncatedResolutionChain I_C (n + 1)).d (k + 1) k =
          truncatedResolutionD I_C (n + 1) k := by
        dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
      rw [hdH, hdC]
      cases k with
      | zero =>
        change (if h : 1 ≤ n + 1 then _ else 0) ≫ truncatedResolutionD I_C (n + 1) 0 =
          H.truncD (n + 1) 0 ≫ HomologicalComplex.cyclesMap H.cocomplexProj (n + 1)
        have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        simp only [h1, ↓reduceDIte, truncD, truncatedResolutionD]
        rw [← cancel_mono (I_C.cocomplex.iCycles (n + 1))]
        simp only [Category.assoc, eqToHom_refl, Category.id_comp,
          HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i,
          HomologicalComplex.toCycles_i_assoc]
        have hcomm := H.cocomplexProj.comm (n + 1 - 1) (n + 1)
        dsimp only [cocomplex, cocomplexProj] at hcomm ⊢
        exact hcomm
      | succ k =>
        change (if h : k + 2 ≤ n + 1 then _ else 0) ≫ truncatedResolutionD I_C (n + 1) (k + 1) =
          H.truncD (n + 1) (k + 1) ≫ (if h : k + 1 ≤ n + 1 then _ else 0)
        dsimp only [truncD, truncatedResolutionD]
        by_cases h1 : k + 2 ≤ n + 1
        · have h2 : k + 1 ≤ n + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hcomm := H.cocomplexProj.comm (n + 1 - (k + 2)) (n + 1 - (k + 1))
          have h1' : (eqToHom (by simp [cocomplex, truncChain, truncObj, h1] :
              (H.truncChain (n + 1)).X (k + 2) =
                (I_A.cocomplex.X (n + 1 - (k + 2)) ⊞ I_C.cocomplex.X (n + 1 - (k + 2)))) ≫
              (biprod.snd : I_A.cocomplex.X (n + 1 - (k + 2)) ⊞ I_C.cocomplex.X (n + 1 - (k + 2)) ⟶ _)) ≫
              I_C.cocomplex.d (n + 1 - (k + 2)) (n + 1 - (k + 1)) =
              (eqToHom (by simp [cocomplex, truncChain, truncObj, h1] :
              (H.truncChain (n + 1)).X (k + 2) = H.cocomplex.X (n + 1 - (k + 2))) ≫
              H.cocomplex.d (n + 1 - (k + 2)) (n + 1 - (k + 1))) ≫
              (biprod.snd : H.cocomplex.X (n + 1 - (k + 1)) ⟶ _) := by
            rw [Category.assoc, Category.assoc]
            exact congrArg (eqToHom (by simp [cocomplex, truncChain, truncObj, h1]) ≫ ·) hcomm
          simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using
            congrArg (· ≫ eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, h2] :
              I_C.cocomplex.X (n + 1 - (k + 1)) =
                (truncatedResolutionChain I_C (n + 1)).X (k + 1))) h1'
        · simp only [h1, ↓reduceDIte, zero_comp])

/-- Degree-`0` connecting morphism `f_0 : Z^{n+1}(I_C) ⟶ Z^{n+2}(I_A)` given by restricting
`t^{n+1}` to `(n + 1)`-cocycles (`#3920#issuecomment-8040434721`). -/
def connectingZero (n : ℕ) : I_C.cocomplex.cycles (n + 1) ⟶ I_A.cocomplex.cycles (n + 2) :=
  I_A.cocomplex.liftCycles (I_C.cocomplex.iCycles (n + 1) ≫ H.t (n + 1)) (n + 3) (by simp) <| by
    have hcomp := H.t_comp (n + 1)
    have h0 : I_C.cocomplex.iCycles (n + 1) ≫
        (H.t (n + 1) ≫ I_A.cocomplex.d (n + 2) (n + 3) +
          I_C.cocomplex.d (n + 1) (n + 2) ≫ H.t (n + 2)) = 0 := by
      rw [hcomp, comp_zero]
    rw [Preadditive.comp_add, HomologicalComplex.iCycles_d_assoc, zero_comp, add_zero] at h0
    simpa [Category.assoc] using h0

@[reassoc (attr := simp)]
theorem connectingZero_iCycles (n : ℕ) :
    H.connectingZero n ≫ I_A.cocomplex.iCycles (n + 2) =
      I_C.cocomplex.iCycles (n + 1) ≫ H.t (n + 1) :=
  I_A.cocomplex.liftCycles_i _ _ _ _

/-- **Explicit horseshoe connecting chain map `f : D_{n+1}(C) ⟶ D_{n+2}(A)`
(`#3920#issuecomment-8040434721`).**
- Degree `0`: `f_0 = t^{n+1}|_{Z^{n+1}(I_C)} : Z^{n+1}(I_C) ⟶ Z^{n+2}(I_A)`.
- Degree `k` (`1 ≤ k ≤ n + 1`): `f_k = (-1)^k • t^{n+1-k} : I_C^{n+1-k} ⟶ I_A^{n+2-k}`.
- Degree `k > n + 1`: `0`. -/
def connectingChainMap (n : ℕ) :
    truncatedResolutionChain I_C (n + 1) ⟶ truncatedResolutionChain I_A (n + 2) :=
  ChainComplex.ofHom
    (fun k ↦ match k with
      | 0 => H.connectingZero n
      | k + 1 =>
        if h : k + 1 ≤ n + 1 then
          have h2 : k + 1 ≤ n + 2 := by omega
          eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, h]) ≫
            (altSign (k + 1) • H.t (n + 1 - (k + 1))) ≫
            eqToHom (by
              simp only [truncatedResolutionChain, truncatedResolutionObj, h2, ↓reduceIte]
              congr 1; omega)
        else 0)
    (fun k ↦ by
      have hdC : (truncatedResolutionChain I_C (n + 1)).d (k + 1) k =
          truncatedResolutionD I_C (n + 1) k := by
        dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
      have hdA : (truncatedResolutionChain I_A (n + 2)).d (k + 1) k =
          truncatedResolutionD I_A (n + 2) k := by
        dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
      rw [hdC, hdA]
      cases k with
      | zero =>
        change (if h : 1 ≤ n + 1 then _ else 0) ≫ truncatedResolutionD I_A (n + 2) 0 =
          truncatedResolutionD I_C (n + 1) 0 ≫ H.connectingZero n
        have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have h2 : 1 ≤ n + 2 := by omega
        dsimp only [truncatedResolutionD]
        simp only [h1, h2, ↓reduceDIte]
        rw [← cancel_mono (I_A.cocomplex.iCycles (n + 2))]
        simp only [Category.assoc, eqToHom_refl, Category.id_comp,
          connectingZero_iCycles, HomologicalComplex.toCycles_i,
          HomologicalComplex.toCycles_i_assoc]
        have hsign : altSign 1 = -1 := rfl
        rw [hsign, neg_one_zsmul, Preadditive.neg_comp]
        have htc := H.t_comp n
        have hneg : -(H.t n ≫ I_A.cocomplex.d (n + 1) (n + 2)) =
            I_C.cocomplex.d n (n + 1) ≫ H.t (n + 1) :=
          neg_eq_of_add_eq_zero_right htc
        congr 1
      | succ k =>
        change (if h : k + 2 ≤ n + 1 then _ else 0) ≫ truncatedResolutionD I_A (n + 2) (k + 1) =
          truncatedResolutionD I_C (n + 1) (k + 1) ≫ (if h : k + 1 ≤ n + 1 then _ else 0)
        dsimp only [truncatedResolutionD]
        by_cases h1 : k + 2 ≤ n + 1
        · have h2 : k + 1 ≤ n + 1 := by omega
          have h3 : k + 2 ≤ n + 2 := by omega
          have h4 : k + 1 ≤ n + 2 := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          have htc := H.t_comp (n + 1 - (k + 2))
          have hneg : -(H.t (n + 1 - (k + 2)) ≫
              I_A.cocomplex.d (n + 1 - (k + 2) + 1) (n + 1 - (k + 2) + 2)) =
              I_C.cocomplex.d (n + 1 - (k + 2)) (n + 1 - (k + 2) + 1) ≫
              H.t (n + 1 - (k + 2) + 1) :=
            neg_eq_of_add_eq_zero_right htc
          have hstep : altSign (k + 2) • (H.t (n + 1 - (k + 2)) ≫
              I_A.cocomplex.d (n + 1 - (k + 2) + 1) (n + 1 - (k + 2) + 2)) =
              I_C.cocomplex.d (n + 1 - (k + 2)) (n + 1 - (k + 2) + 1) ≫
              (altSign (k + 1) • H.t (n + 1 - (k + 2) + 1)) := by
            rw [altSign_succ, neg_zsmul, Preadditive.comp_zsmul, ← zsmul_neg, hneg]
          have htr : ∀ {a b c : ℕ} (ha : a = n + 1 - (k + 2) + 1)
              (hb : b = n + 1 - (k + 2) + 2) (hc : c = n + 1 - (k + 2) + 1),
              (altSign (k + 2) • H.t (n + 1 - (k + 2))) ≫
                eqToHom (by rw [ha]) ≫ I_A.cocomplex.d a b ≫
                (eqToHom (by rw [hb]) :
                  I_A.cocomplex.X b ⟶ I_A.cocomplex.X (n + 1 - (k + 2) + 2)) =
              I_C.cocomplex.d (n + 1 - (k + 2)) c ≫
                (altSign (k + 1) • H.t c) ≫
                (eqToHom (by rw [hc]) :
                  I_A.cocomplex.X (c + 1) ⟶ I_A.cocomplex.X (n + 1 - (k + 2) + 2)) := by
            rintro _ _ _ rfl rfl rfl
            simpa [Preadditive.zsmul_comp] using hstep
          have htr' := htr (a := n + 2 - (k + 2)) (b := n + 2 - (k + 1))
            (c := n + 1 - (k + 1)) (by omega) (by omega) (by omega)
          have htr'' := congrArg (fun φ ↦
            eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, h1] :
              (truncatedResolutionChain I_C (n + 1)).X (k + 2) =
                I_C.cocomplex.X (n + 1 - (k + 2))) ≫ φ ≫
            eqToHom (by
              show I_A.cocomplex.X (n + 1 - (k + 2) + 1 + 1) =
                (truncatedResolutionChain I_A (n + 2)).X (k + 1)
              simp only [truncatedResolutionChain, truncatedResolutionObj, h4, ↓reduceIte]
              congr 1; omega)) htr'
          simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, Category.comp_id] using htr''
        · simp only [h1, ↓reduceDIte, zero_comp])

/-- Path-complex map `H.truncChain (n + 1) ⟶ P(D_{n+2}(A))` sending
`(a', c) ↦ (f_k(c), (-1)^{k+1} a')` (`#3920#issuecomment-8040434721`). -/
def truncToPath (n : ℕ) :
    H.truncChain (n + 1) ⟶ pathComplex (truncatedResolutionChain I_A (n + 2)) :=
  let T := truncatedResolutionChain I_A (n + 2)
  ChainComplex.ofHom
    (fun k ↦ match k with
      | 0 =>
        -(H.cocomplex.iCycles (n + 1) ≫ biprod.fst ≫
          eqToHom (by
            simp [pathComplex, pathComplexObj, truncatedResolutionChain,
              truncatedResolutionObj]))
      | k + 1 =>
        if h : k + 1 ≤ n + 1 then
          have h2 : k + 1 ≤ n + 2 := by omega
          have h3 : k + 2 ≤ n + 2 := by omega
          eqToHom (by simp [cocomplex, truncChain, truncObj, h] :
              (H.truncChain (n + 1)).X (k + 1) =
                (I_A.cocomplex.X (n + 1 - (k + 1)) ⊞ I_C.cocomplex.X (n + 1 - (k + 1)))) ≫
            biprod.desc
              ((altSign (k + 2) •
                eqToHom (by
                  show I_A.cocomplex.X (n + 1 - (k + 1)) = T.X (k + 2)
                  simp only [T, truncatedResolutionChain, truncatedResolutionObj, h3, ↓reduceIte]
                  congr 1; omega)) ≫
                (biprod.inr : T.X (k + 2) ⟶ T.X (k + 1) ⊞ T.X (k + 2)))
              (((altSign (k + 1) • H.t (n + 1 - (k + 1))) ≫
                eqToHom (by
                  show I_A.cocomplex.X (n + 1 - (k + 1) + 1) = T.X (k + 1)
                  simp only [T, truncatedResolutionChain, truncatedResolutionObj, h2, ↓reduceIte]
                  congr 1; omega)) ≫
                (biprod.inl : T.X (k + 1) ⟶ T.X (k + 1) ⊞ T.X (k + 2)))
        else 0)
    (fun k ↦ by
      have hdH : (H.truncChain (n + 1)).d (k + 1) k = H.truncD (n + 1) k := by
        dsimp only [truncChain]; exact ChainComplex.of_d _ _ _
      have hdP : (pathComplex T).d (k + 1) k = pathComplexD T k := by
        dsimp only [pathComplex]; exact ChainComplex.of_d _ _ _
      rw [hdH, hdP]
      cases k with
      | zero =>
        change (if h : 1 ≤ n + 1 then _ else 0) ≫ pathComplexD T 0 =
          H.truncD (n + 1) 0 ≫ _
        have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have h3 : 2 ≤ n + 2 := by omega
        dsimp only [truncD, pathComplexD]
        simp only [h1, ↓reduceDIte, Category.assoc, Preadditive.comp_neg,
          HomologicalComplex.toCycles_i_assoc]
        rw [← Preadditive.comp_neg]
        apply congrArg (eqToHom (by simp [cocomplex, truncChain, truncObj, h1] :
          (H.truncChain (n + 1)).X 1 = (I_A.cocomplex.X n ⊞ I_C.cocomplex.X n)) ≫ ·)
        have hd_B : H.cocomplex.d (n + 1 - 1) (n + 1) =
            biprod.desc (I_A.cocomplex.d n (n + 1) ≫ biprod.inl)
              (H.t n ≫ biprod.inl + I_C.cocomplex.d n (n + 1) ≫ biprod.inr) := by
          dsimp only [cocomplex]
          exact CochainComplex.of_d _ _ n
        rw [hd_B]
        have hdT : T.d 2 1 = truncatedResolutionD I_A (n + 2) 1 := by
          dsimp only [T, truncatedResolutionChain]
          exact ChainComplex.of_d _ _ _
        rw [hdT]
        dsimp only [truncatedResolutionD]
        simp only [h3, ↓reduceDIte]
        apply biprod.hom_ext'
        · simp only [biprod.inl_desc_assoc, biprod.inr_desc, Preadditive.comp_neg,
            Category.assoc, biprod.inl_fst_assoc,
            eqToHom_refl, Category.id_comp, altSign_succ, altSign_zero,
            neg_neg, one_zsmul]
          have htr : ∀ {a b : ℕ} (ha : a = n) (hb : b = n + 1),
              eqToHom (by rw [ha]) ≫ I_A.cocomplex.d a b ≫ eqToHom (by rw [hb]) =
              I_A.cocomplex.d n (n + 1) := by
            rintro _ _ rfl rfl; simp
          have htr' := htr (a := n + 2 - 2) (b := n + 2 - 1) (by omega) (by omega)
          simpa [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg] using
            congrArg Neg.neg htr'
        · simp only [biprod.inr_desc_assoc, biprod.inl_desc, Category.comp_id,
            Preadditive.add_comp, Preadditive.comp_neg, Preadditive.neg_comp,
            Category.assoc, biprod.inl_fst_assoc, biprod.inr_fst_assoc, zero_comp, comp_zero,
            add_zero, altSign_succ, altSign_zero, neg_one_zsmul]
          rfl
      | succ k =>
        change (if h : k + 2 ≤ n + 1 then _ else 0) ≫ pathComplexD T (k + 1) =
          H.truncD (n + 1) (k + 1) ≫ (if h : k + 1 ≤ n + 1 then _ else 0)
        dsimp only [truncD, pathComplexD]
        by_cases h1 : k + 2 ≤ n + 1
        · have h2 : k + 1 ≤ n + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hof : ∀ {j1 j2 : ℕ} (hj : j1 + 1 = j2),
              H.cocomplex.d j1 j2 =
                biprod.desc
                  (I_A.cocomplex.d j1 j2 ≫ biprod.inl)
                  (H.t j1 ≫ eqToHom (by rw [hj]) ≫ biprod.inl +
                    I_C.cocomplex.d j1 j2 ≫ biprod.inr) := by
            rintro j1 _ rfl
            dsimp only [cocomplex]
            rw [CochainComplex.of_d]
            simp
          have hd_B := hof (j1 := n + 1 - (k + 2)) (j2 := n + 1 - (k + 1)) (by omega)
          have hdT1 : T.d (k + 2) (k + 1) = truncatedResolutionD I_A (n + 2) (k + 1) := by
            dsimp only [T, truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
          have hdT2 : T.d (k + 3) (k + 2) = truncatedResolutionD I_A (n + 2) (k + 2) := by
            dsimp only [T, truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          apply congrArg (eqToHom (by simp [cocomplex, truncChain, truncObj, h1] :
            (H.truncChain (n + 1)).X (k + 2) =
              (I_A.cocomplex.X (n + 1 - (k + 2)) ⊞ I_C.cocomplex.X (n + 1 - (k + 2)))) ≫ ·)
          rw [hd_B, hdT1, hdT2]
          dsimp only [truncatedResolutionD]
          have ha2 : k + 2 ≤ n + 2 := by omega
          have ha3 : k + 3 ≤ n + 2 := by omega
          simp only [ha2, ha3, ↓reduceDIte]
          apply biprod.hom_ext'
          · simp only [biprod.inl_desc_assoc, biprod.inl_desc, biprod.inr_desc, Category.assoc,
              Preadditive.zsmul_comp, Preadditive.comp_neg,
              Preadditive.neg_comp, eqToHom_trans_assoc,
              altSign_succ (k + 2), neg_zsmul, zsmul_neg, neg_neg]
            have htr : ∀ {a b c d : ℕ} (ha : a = c) (hb : b = d),
                I_A.cocomplex.d a b ≫ eqToHom (by rw [hb]) =
                eqToHom (by rw [ha]) ≫ I_A.cocomplex.d c d := by
              rintro _ _ _ _ rfl rfl; simp
            have htr' := htr (a := n + 1 - (k + 2)) (b := n + 1 - (k + 1))
              (c := n + 2 - (k + 3)) (d := n + 2 - (k + 2)) (by omega) (by omega)
            simpa only [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
              eqToHom_trans_assoc] using
              congrArg (fun φ ↦ (altSign (k + 2) • φ) ≫ eqToHom (by
                show I_A.cocomplex.X (n + 2 - (k + 2)) = T.X (k + 2)
                simp only [T, truncatedResolutionChain, truncatedResolutionObj, ha2, ↓reduceIte]) ≫
                biprod.inr) htr'.symm
          · simp only [biprod.inr_desc_assoc, biprod.inl_desc, Category.assoc,
              Preadditive.add_comp, Preadditive.comp_add, Preadditive.zsmul_comp,
              Preadditive.comp_zsmul, smul_add, eqToHom_trans_assoc]
            have htc := H.t_comp (n + 1 - (k + 2))
            have hneg : -(H.t (n + 1 - (k + 2)) ≫
                I_A.cocomplex.d (n + 1 - (k + 2) + 1) (n + 1 - (k + 2) + 2)) =
                I_C.cocomplex.d (n + 1 - (k + 2)) (n + 1 - (k + 2) + 1) ≫
                H.t (n + 1 - (k + 2) + 1) :=
              neg_eq_of_add_eq_zero_right htc
            refine (add_comm _ _).trans ?_
            congr 1
            rw [altSign_succ (k + 1), neg_zsmul, ← zsmul_neg]
            have htr : ∀ {a b c : ℕ} (ha : a = n + 1 - (k + 2) + 1)
                (hb : b = n + 1 - (k + 2) + 2) (hc : c = n + 1 - (k + 2) + 1),
                -(H.t (n + 1 - (k + 2)) ≫ eqToHom (by rw [ha]) ≫ I_A.cocomplex.d a b ≫
                  (eqToHom (by rw [hb]) :
                    I_A.cocomplex.X b ⟶ I_A.cocomplex.X (n + 1 - (k + 2) + 2))) =
                I_C.cocomplex.d (n + 1 - (k + 2)) c ≫ H.t c ≫
                  (eqToHom (by rw [hc]) :
                    I_A.cocomplex.X (c + 1) ⟶ I_A.cocomplex.X (n + 1 - (k + 2) + 2)) := by
              rintro _ _ _ rfl rfl rfl
              simpa using hneg
            have htr' := htr (a := n + 2 - (k + 2)) (b := n + 2 - (k + 1))
              (c := n + 1 - (k + 1)) (by omega) (by omega) (by omega)
            simpa [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul] using
              congrArg (fun φ ↦ (altSign (k + 1) • φ) ≫ eqToHom (by
                show I_A.cocomplex.X (n + 1 - (k + 2) + 1 + 1) = T.X (k + 1)
                simp only [T, truncatedResolutionChain, truncatedResolutionObj,
                  show k + 1 ≤ n + 2 by omega, ↓reduceIte]
                congr 1; omega) ≫ biprod.inl) htr'
        · simp only [h1, ↓reduceDIte, zero_comp])

/-- The commuting square `H.truncProj n ≫ H.connectingChainMap n = H.truncToPath n ≫ pathComplexProj`. -/
theorem truncProj_comp_connectingChainMap (n : ℕ) :
    H.truncProj n ≫ H.connectingChainMap n =
      H.truncToPath n ≫ pathComplexProj (truncatedResolutionChain I_A (n + 2)) := by
  let T := truncatedResolutionChain I_A (n + 2)
  ext k
  cases k with
  | zero =>
    dsimp only [HomologicalComplex.comp_f, truncProj, connectingChainMap, truncToPath,
      pathComplexProj, ChainComplex.ofHom]
    rw [← cancel_mono (I_A.cocomplex.iCycles (n + 2)), Category.assoc, Category.assoc,
      connectingZero_iCycles, HomologicalComplex.cyclesMap_i_assoc]
    have hdT : T.d 1 0 = truncatedResolutionD I_A (n + 2) 0 := by
      dsimp only [T, truncatedResolutionChain]
      exact ChainComplex.of_d _ _ _
    rw [hdT]
    dsimp only [truncatedResolutionD]
    have h2 : 1 ≤ n + 2 := by omega
    simp only [h2, ↓reduceDIte, Preadditive.neg_comp, Category.assoc,
      eqToHom_refl, Category.id_comp, HomologicalComplex.toCycles_i]
    have h0 : H.cocomplex.iCycles (n + 1) ≫ H.cocomplex.d (n + 1) (n + 2) ≫ biprod.fst = 0 := by
      rw [HomologicalComplex.iCycles_d_assoc, zero_comp]
    have hdB : H.cocomplex.d (n + 1) (n + 2) ≫ biprod.fst =
        biprod.fst ≫ I_A.cocomplex.d (n + 1) (n + 2) + biprod.snd ≫ H.t (n + 1) := by
      have hof : H.cocomplex.d (n + 1) (n + 2) =
          biprod.desc (I_A.cocomplex.d (n + 1) (n + 2) ≫ biprod.inl)
            (H.t (n + 1) ≫ biprod.inl + I_C.cocomplex.d (n + 1) (n + 2) ≫ biprod.inr) := by
        dsimp only [cocomplex]
        exact CochainComplex.of_d _ _ _
      rw [hof]
      apply biprod.hom_ext' <;> simp [Preadditive.comp_add, Preadditive.add_comp]
    rw [hdB, Preadditive.comp_add] at h0
    have hneg : H.cocomplex.iCycles (n + 1) ≫ biprod.snd ≫ H.t (n + 1) =
        -(H.cocomplex.iCycles (n + 1) ≫ biprod.fst ≫ I_A.cocomplex.d (n + 1) (n + 2)) :=
      eq_neg_of_add_eq_zero_right h0
    have hproj : H.cocomplexProj.f (n + 1) = biprod.snd := rfl
    rw [hproj]
    simpa [Nat.add_sub_cancel, Category.assoc] using hneg
  | succ k =>
    dsimp only [HomologicalComplex.comp_f, truncProj, connectingChainMap, truncToPath,
      pathComplexProj, ChainComplex.ofHom]
    split_ifs with h
    · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      apply congrArg (eqToHom (by simp [cocomplex, truncChain, truncObj, h] :
        (H.truncChain (n + 1)).X (k + 1) =
          (I_A.cocomplex.X (n + 1 - (k + 1)) ⊞ I_C.cocomplex.X (n + 1 - (k + 1)))) ≫ ·)
      apply biprod.hom_ext' <;> simp
    · rw [zero_comp, zero_comp]

/-- **Strict pullback witness (`#3920#issuecomment-8040434721`).**
The truncated horseshoe chain complex `H.truncChain (n + 1)` is a **strict pullback** of
`H.connectingChainMap n : D_{n+1}(C) ⟶ D_{n+2}(A)` along the contractible path-space projection
`pathComplexProj : P(D_{n+2}(A)) ⟶ D_{n+2}(A)` in `ChainComplex 𝒜 ℕ`. -/
def truncChainIsPullback (n : ℕ) :
    IsLimit (PullbackCone.mk (H.truncProj n) (H.truncToPath n)
      (H.truncProj_comp_connectingChainMap n)) := by
  let T := truncatedResolutionChain I_A (n + 2)
  refine PullbackCone.IsLimit.mk (H.truncProj_comp_connectingChainMap n)
    (fun s ↦
      ({ f := fun k ↦ (match k with
          | 0 =>
            H.cocomplex.liftCycles
              (biprod.lift
                (-(s.snd.f 0 ≫ eqToHom (by
                  simp [pathComplex, pathComplexObj, truncatedResolutionChain,
                    truncatedResolutionObj])))
                (s.fst.f 0 ≫ I_C.cocomplex.iCycles (n + 1)))
              (n + 2) (by simp) <| by
                have hof : H.cocomplex.d (n + 1) (n + 2) =
                    biprod.desc (I_A.cocomplex.d (n + 1) (n + 2) ≫ biprod.inl)
                      (H.t (n + 1) ≫ biprod.inl + I_C.cocomplex.d (n + 1) (n + 2) ≫ biprod.inr) := by
                  dsimp only [cocomplex]
                  exact CochainComplex.of_d _ _ _
                rw [hof]
                apply biprod.hom_ext
                · simp only [Category.assoc, biprod.lift_desc, Preadditive.neg_comp,
                    Preadditive.comp_add, Preadditive.add_comp, biprod.inl_fst, biprod.inr_fst,
                    Category.comp_id, comp_zero, add_zero, zero_comp]
                  have hcond := congrArg (fun φ : (s.pt ⟶ T) ↦ φ.f 0 ≫ I_A.cocomplex.iCycles (n + 2))
                    s.condition
                  simp only [HomologicalComplex.comp_f, Category.assoc] at hcond
                  have hdT : T.d 1 0 = truncatedResolutionD I_A (n + 2) 0 := by
                    dsimp only [T, truncatedResolutionChain]
                    exact ChainComplex.of_d _ _ _
                  change s.fst.f 0 ≫ H.connectingZero n ≫ I_A.cocomplex.iCycles (n + 2) =
                    s.snd.f 0 ≫ T.d 1 0 ≫ I_A.cocomplex.iCycles (n + 2) at hcond
                  rw [connectingZero_iCycles, hdT] at hcond
                  dsimp only [truncatedResolutionD] at hcond
                  have h2 : 1 ≤ n + 2 := by omega
                  simp only [h2, ↓reduceDIte, Category.assoc, HomologicalComplex.toCycles_i] at hcond
                  have hcond' : s.fst.f 0 ≫ I_C.cocomplex.iCycles (n + 1) ≫ H.t (n + 1) =
                      s.snd.f 0 ≫ eqToHom (by
                        simp [pathComplex, pathComplexObj, truncatedResolutionChain,
                          truncatedResolutionObj]) ≫ I_A.cocomplex.d (n + 1) (n + 2) := by
                    dsimp only [T, pathComplex, pathComplexObj, truncatedResolutionChain,
                      truncatedResolutionObj] at hcond ⊢
                    simpa [Category.id_comp] using hcond
                  rw [hcond', neg_add_cancel]
                · simp only [Category.assoc, biprod.lift_desc, Preadditive.neg_comp,
                    Preadditive.comp_add, Preadditive.add_comp, biprod.inl_snd, biprod.inr_snd,
                    Category.comp_id, comp_zero, zero_add, neg_zero, zero_comp,
                    HomologicalComplex.iCycles_d]
          | k + 1 =>
            if h : k + 1 ≤ n + 1 then
              have h3 : k + 2 ≤ n + 2 := by omega
              (biprod.lift
                ((altSign (k + 2) •
                  (s.snd.f (k + 1) ≫ biprod.snd ≫
                    (eqToHom (by
                      have heq : n + 2 - (k + 2) = n + 1 - (k + 1) := by omega
                      simp [T, truncatedResolutionChain,
                        truncatedResolutionObj, h3, heq]) :
                      T.X (k + 2) ⟶ I_A.cocomplex.X (n + 1 - (k + 1))))))
                (s.fst.f (k + 1) ≫
                  (eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, h]) :
                    (truncatedResolutionChain I_C (n + 1)).X (k + 1) ⟶
                      I_C.cocomplex.X (n + 1 - (k + 1)))) :
                s.pt.X (k + 1) ⟶
                  I_A.cocomplex.X (n + 1 - (k + 1)) ⊞ I_C.cocomplex.X (n + 1 - (k + 1))) ≫
                eqToHom (by simp [cocomplex, truncChain, truncObj, h])
            else 0)
         comm' := fun i j hij ↦ by
          obtain rfl : i = j + 1 := hij.symm
          cases j with
          | zero =>
            have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
            have h3 : 2 ≤ n + 2 := by omega
            simp only [h1, ↓reduceDIte]
            rw [← cancel_mono (H.cocomplex.iCycles (n + 1))]
            simp only [Category.assoc]
            rw [HomologicalComplex.liftCycles_i]
            have hd_tr : (H.truncChain (n + 1)).d 1 0 = H.truncD (n + 1) 0 := by
              dsimp only [truncChain]
              exact ChainComplex.of_d _ _ _
            rw [hd_tr]
            dsimp only [truncD]
            simp only [h1, ↓reduceDIte, eqToHom_refl,
              Category.id_comp, HomologicalComplex.toCycles_i]
            have hof : H.cocomplex.d (n + 1 - 1) (n + 1) =
                biprod.desc (I_A.cocomplex.d n (n + 1) ≫ biprod.inl)
                  (H.t n ≫ biprod.inl + I_C.cocomplex.d n (n + 1) ≫ biprod.inr) := by
              dsimp only [cocomplex]
              exact CochainComplex.of_d _ _ n
            rw [hof]
            have hs_fst := s.fst.comm 1 0
            have hs_snd := s.snd.comm 1 0
            have hdC : (truncatedResolutionChain I_C (n + 1)).d 1 0 =
                truncatedResolutionD I_C (n + 1) 0 := by
              dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
            have hdP : (pathComplex T).d 1 0 = pathComplexD T 0 := by
              dsimp only [pathComplex]; exact ChainComplex.of_d _ _ _
            rw [hdC] at hs_fst
            rw [hdP] at hs_snd
            dsimp only [truncatedResolutionD] at hs_fst
            simp only [h1, ↓reduceDIte] at hs_fst
            have hcond1 := congrArg (fun φ : (s.pt ⟶ T) ↦ φ.f 1) s.condition
            dsimp only [HomologicalComplex.comp_f, connectingChainMap, pathComplexProj,
              ChainComplex.ofHom] at hcond1
            simp only [h1, ↓reduceDIte] at hcond1
            apply biprod.hom_ext
            · simp only [Category.assoc, biprod.lift_desc, biprod.lift_fst,
                Preadditive.comp_add, Preadditive.add_comp, biprod.inl_fst, biprod.inr_fst,
                Category.comp_id, comp_zero, add_zero, altSign_succ, altSign_zero, neg_neg,
                one_zsmul]
              have hdT2 : T.d 2 1 = truncatedResolutionD I_A (n + 2) 1 := by
                dsimp only [T, truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
              have hs_snd' := congrArg (· ≫ (eqToHom (by
                simp [T, pathComplex, pathComplexObj, truncatedResolutionChain,
                  truncatedResolutionObj]) : (pathComplex T).X 0 ⟶ I_A.cocomplex.X (n + 1))) hs_snd
              dsimp only [pathComplexD] at hs_snd'
              have hdesc : biprod.desc (𝟙 (T.X 1)) (-T.d 2 1) =
                  biprod.fst - biprod.snd ≫ T.d 2 1 := by
                apply biprod.hom_ext' <;> simp
              rw [hdesc, Preadditive.comp_sub, Preadditive.sub_comp] at hs_snd'
              rw [← Category.assoc, ← hcond1, Category.assoc] at hs_snd'
              have hsign1 : altSign 1 = -1 := rfl
              rw [hsign1, neg_one_zsmul, Preadditive.neg_comp, Preadditive.comp_neg] at hs_snd'
              rw [hdT2] at hs_snd'
              dsimp only [truncatedResolutionD] at hs_snd'
              simp only [h3, ↓reduceDIte, Category.assoc, eqToHom_refl,
                Category.id_comp, Category.comp_id, Preadditive.comp_neg] at hs_snd' ⊢
              rw [Category.id_comp]
              have hneg := congrArg Neg.neg hs_snd'
              rw [neg_sub, sub_neg_eq_add] at hneg
              exact hneg
            · simp only [Category.assoc, biprod.lift_desc, biprod.lift_snd, Preadditive.comp_add,
                Preadditive.add_comp, biprod.inl_snd, biprod.inr_snd, Category.comp_id, comp_zero,
                zero_add]
              have hs_fst' := congrArg (· ≫ I_C.cocomplex.iCycles (n + 1)) hs_fst
              simpa [Category.assoc, HomologicalComplex.toCycles_i, Nat.add_sub_cancel] using hs_fst'
          | succ k =>
            have hd_tr : (H.truncChain (n + 1)).d (k + 2) (k + 1) = H.truncD (n + 1) (k + 1) := by
              dsimp only [truncChain]; exact ChainComplex.of_d _ _ _
            rw [hd_tr]
            dsimp only [truncD]
            by_cases h1 : k + 2 ≤ n + 1 <;> by_cases h2 : k + 1 ≤ n + 1
            · simp only [h1, h2, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
                Category.id_comp]
              have hof : ∀ {j1 j2 : ℕ} (hj : j1 + 1 = j2),
                  H.cocomplex.d j1 j2 =
                    biprod.desc
                      (I_A.cocomplex.d j1 j2 ≫ biprod.inl)
                      (H.t j1 ≫ eqToHom (by rw [hj]) ≫ biprod.inl +
                        I_C.cocomplex.d j1 j2 ≫ biprod.inr) := by
                rintro j1 _ rfl
                dsimp only [cocomplex]
                rw [CochainComplex.of_d]
                simp
              rw [hof (by omega)]
              have hs_fst := s.fst.comm (k + 2) (k + 1)
              have hs_snd := s.snd.comm (k + 2) (k + 1)
              have hdC : (truncatedResolutionChain I_C (n + 1)).d (k + 2) (k + 1) =
                  truncatedResolutionD I_C (n + 1) (k + 1) := by
                dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
              have hdP : (pathComplex T).d (k + 2) (k + 1) = pathComplexD T (k + 1) := by
                dsimp only [pathComplex]; exact ChainComplex.of_d _ _ _
              rw [hdC] at hs_fst
              rw [hdP] at hs_snd
              dsimp only [truncatedResolutionD] at hs_fst
              simp only [h1, ↓reduceDIte] at hs_fst
              have hcondk := congrArg (fun φ : (s.pt ⟶ T) ↦ φ.f (k + 2)) s.condition
              simp only [HomologicalComplex.comp_f, connectingChainMap, pathComplexProj,
                ChainComplex.ofHom, h1, ↓reduceDIte] at hcondk
              have hk1 : k ≤ n := Nat.le_of_succ_le_succ h2
              rw [← cancel_mono (eqToHom (by simp [cocomplex, truncChain, truncObj, hk1] :
                (H.truncChain (n + 1)).X (k + 1) =
                  (I_A.cocomplex.X (n + 1 - (k + 1)) ⊞ I_C.cocomplex.X (n + 1 - (k + 1)))))]
              simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
              apply biprod.hom_ext
              · simp only [Category.assoc, biprod.lift_desc, biprod.lift_fst,
                  Preadditive.comp_add, Preadditive.add_comp, Preadditive.zsmul_comp,
                  Preadditive.comp_zsmul, biprod.inl_fst, biprod.inr_fst, Category.comp_id,
                  comp_zero, add_zero]
                have hs_snd' := congrArg (· ≫ biprod.snd) hs_snd
                dsimp only [pathComplexD] at hs_snd'
                have hdesc : biprod.desc (T.d (k + 2) (k + 1) ≫ biprod.inl + biprod.inr)
                    (-T.d (k + 3) (k + 2) ≫ biprod.inr) ≫ biprod.snd =
                    biprod.fst - biprod.snd ≫ T.d (k + 3) (k + 2) := by
                  apply biprod.hom_ext' <;> simp [Preadditive.add_comp]
                rw [Category.assoc, hdesc, Preadditive.comp_sub, ← Category.assoc, ← hcondk] at hs_snd'
                have hdT3 : T.d (k + 3) (k + 2) = truncatedResolutionD I_A (n + 2) (k + 2) := by
                  dsimp only [T, truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
                rw [hdT3] at hs_snd'
                dsimp only [truncatedResolutionD] at hs_snd'
                have ha3 : k + 3 ≤ n + 2 := by omega
                simp only [ha3, ↓reduceDIte] at hs_snd'
                have hhs := congrArg (· ≫ (eqToHom (by
                  have heq : n + 2 - (k + 2) = n + 1 - (k + 1) := by omega
                  simp [T, truncatedResolutionChain, truncatedResolutionObj,
                    show k + 2 ≤ n + 2 by omega, heq]) :
                  T.X (k + 2) ⟶ I_A.cocomplex.X (n + 1 - (k + 1)))) hs_snd'
                simp only [Preadditive.sub_comp, Category.assoc, eqToHom_trans] at hhs
                have hmul := congrArg (altSign (k + 2) • ·) hhs
                rw [smul_sub] at hmul
                simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
                  altSign_mul_self, one_zsmul] at hmul
                have hsign : altSign (k + 3) = -altSign (k + 2) := altSign_succ (k + 2)
                rw [hsign, neg_zsmul]
                have htr : ∀ {a b : ℕ} (ha : a = n + 1 - (k + 2)) (hb : b = n + 1 - (k + 1))
                    (hX : T.X (k + 3) = I_A.cocomplex.X a),
                    s.snd.f (k + 2) ≫ biprod.snd ≫ eqToHom hX ≫
                      I_A.cocomplex.d a b ≫ eqToHom (by rw [hb]) =
                    s.snd.f (k + 2) ≫ biprod.snd ≫ eqToHom (hX.trans (by rw [ha])) ≫
                      I_A.cocomplex.d (n + 1 - (k + 2)) (n + 1 - (k + 1)) := by
                  rintro _ _ rfl rfl hX
                  simp
                have htr_d := htr (a := n + 2 - (k + 3)) (b := n + 2 - (k + 2)) (by omega) (by omega)
                  (by simp [T, truncatedResolutionChain, truncatedResolutionObj, ha3])
                rw [htr_d] at hmul
                refine (add_comm _ _).trans ?_
                rw [← sub_eq_add_neg]
                simpa only [Category.assoc] using hmul
              · simp only [Category.assoc, biprod.lift_desc, biprod.lift_snd,
                  Preadditive.comp_add, Preadditive.add_comp, biprod.inl_snd, biprod.inr_snd,
                  Category.comp_id, comp_zero, zero_add]
                have hs_fst' := congrArg (· ≫ (eqToHom (by
                  simp [truncatedResolutionChain, truncatedResolutionObj, hk1]) :
                  (truncatedResolutionChain I_C (n + 1)).X (k + 1) ⟶
                    I_C.cocomplex.X (n + 1 - (k + 1)))) hs_fst
                simpa [Category.assoc] using hs_fst'
            · omega
            · simp only [h1, h2, ↓reduceDIte, zero_comp]
              have hfst0 : s.fst.f (k + 2) = 0 :=
                ((isZero_zero 𝒜).of_iso (eqToIso (by
                  simp [truncatedResolutionChain, truncatedResolutionObj, h1]))).eq_of_tgt _ _
              have hcondk := congrArg (fun φ : (s.pt ⟶ T) ↦ φ.f (k + 2)) s.condition
              simp only [HomologicalComplex.comp_f, connectingChainMap, pathComplexProj,
                ChainComplex.ofHom, h1, ↓reduceDIte, comp_zero] at hcondk
              have hTnext : IsZero (T.X (k + 3)) := by
                have hnot : ¬ k + 3 ≤ n + 2 := by omega
                exact (isZero_zero 𝒜).of_iso (eqToIso (by
                  simp [T, truncatedResolutionChain, truncatedResolutionObj, hnot]))
              have hsnd0 : s.snd.f (k + 2) = 0 := by
                apply biprod.hom_ext
                · rw [zero_comp, ← hcondk]
                · exact hTnext.eq_of_tgt _ _
              have hs_fst := s.fst.comm (k + 2) (k + 1)
              have hs_snd := s.snd.comm (k + 2) (k + 1)
              rw [hfst0, zero_comp] at hs_fst
              rw [hsnd0, zero_comp] at hs_snd
              have hk1 : k ≤ n := Nat.le_of_succ_le_succ h2
              rw [← cancel_mono (eqToHom (by simp [cocomplex, truncChain, truncObj, hk1] :
                (H.truncChain (n + 1)).X (k + 1) =
                  (I_A.cocomplex.X (n + 1 - (k + 1)) ⊞ I_C.cocomplex.X (n + 1 - (k + 1)))))]
              simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
              apply biprod.hom_ext
              · simp only [Category.assoc, biprod.lift_fst, Preadditive.comp_zsmul, zero_comp]
                rw [← Category.assoc, ← Category.assoc, hs_snd.symm, zero_comp, zero_comp, smul_zero]
              · simp only [Category.assoc, biprod.lift_snd, zero_comp]
                rw [← Category.assoc, hs_fst.symm, zero_comp]
            · simp only [h1, h2, ↓reduceDIte, comp_zero] } : s.pt ⟶ H.truncChain (n + 1)))
    (fun s ↦ by
      ext k
      cases k with
      | zero =>
        dsimp only [HomologicalComplex.comp_f, truncProj, ChainComplex.ofHom]
        rw [← cancel_mono (I_C.cocomplex.iCycles (n + 1)), Category.assoc,
          HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc]
        exact biprod.lift_snd _ _
      | succ k =>
        dsimp only [HomologicalComplex.comp_f, truncProj, ChainComplex.ofHom]
        by_cases h : k + 1 ≤ n + 1
        · simp only [h, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, biprod.lift_snd_assoc, eqToHom_trans, Category.comp_id]
        · have hk : ¬ k ≤ n := fun hle ↦ h (Nat.succ_le_succ hle)
          simp only [h, ↓reduceDIte]
          exact ((isZero_zero 𝒜).of_iso (eqToIso (by
            simp [truncatedResolutionChain, truncatedResolutionObj, hk]))).eq_of_tgt _ _)
    (fun s ↦ by
      ext k
      cases k with
      | zero =>
        dsimp only [HomologicalComplex.comp_f, truncToPath, ChainComplex.ofHom]
        rw [Preadditive.comp_neg, HomologicalComplex.liftCycles_i_assoc, biprod.lift_fst_assoc,
          Preadditive.neg_comp, neg_neg, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
      | succ k =>
        dsimp only [HomologicalComplex.comp_f, truncToPath, ChainComplex.ofHom]
        by_cases h : k + 1 ≤ n + 1
        · simp only [h, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
          have hcondk := congrArg (fun φ : (s.pt ⟶ T) ↦ φ.f (k + 1)) s.condition
          simp only [HomologicalComplex.comp_f, connectingChainMap, pathComplexProj,
            ChainComplex.ofHom, h, ↓reduceDIte] at hcondk
          apply biprod.hom_ext
          · simp only [Category.assoc, biprod.lift_desc,
              Preadditive.add_comp, biprod.inr_fst, biprod.inl_fst,
              Category.comp_id, comp_zero, zero_add]
            simpa [Category.assoc] using hcondk
          · simp only [Category.assoc, biprod.lift_desc,
              Preadditive.add_comp, biprod.inr_snd, biprod.inl_snd,
              Category.comp_id, comp_zero, add_zero, Preadditive.zsmul_comp,
              Preadditive.comp_zsmul, smul_smul, altSign_mul_self, one_zsmul, eqToHom_trans,
              eqToHom_refl, smul_zero]
        · have hcondk := congrArg (fun φ : (s.pt ⟶ T) ↦ φ.f (k + 1)) s.condition
          simp only [HomologicalComplex.comp_f, connectingChainMap, pathComplexProj,
            ChainComplex.ofHom, h, ↓reduceDIte, comp_zero] at hcondk
          have hTnext : IsZero (T.X (k + 2)) := by
            have hnot : ¬ k + 2 ≤ n + 2 := by omega
            exact (isZero_zero 𝒜).of_iso (eqToIso (by
              simp [T, truncatedResolutionChain, truncatedResolutionObj, hnot]))
          simp only [h, ↓reduceDIte, zero_comp]
          apply biprod.hom_ext
          · rw [zero_comp, ← hcondk]
          · exact hTnext.eq_of_tgt _ _)
    (fun s m hm1 hm2 ↦ by
      ext k
      cases k with
      | zero =>
        rw [← cancel_mono (H.cocomplex.iCycles (n + 1)), HomologicalComplex.liftCycles_i]
        have h1 := congrArg (fun φ : (s.pt ⟶ truncatedResolutionChain I_C (n + 1)) ↦
          φ.f 0 ≫ I_C.cocomplex.iCycles (n + 1)) hm1
        have h2 := congrArg (fun φ : (s.pt ⟶ pathComplex T) ↦ φ.f 0) hm2
        simp only [HomologicalComplex.comp_f, Category.assoc] at h1 h2
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.lift_fst]
          dsimp only [truncToPath, ChainComplex.ofHom] at h2
          rw [Preadditive.comp_neg] at h2
          have h2' := congrArg (fun f ↦ -(f ≫ (eqToHom (by
            simp [T, pathComplex, pathComplexObj, truncatedResolutionChain,
              truncatedResolutionObj]) : (pathComplex T).X 0 ⟶ I_A.cocomplex.X (n + 1)))) h2
          simpa [Category.assoc] using h2'
        · simp only [Category.assoc, biprod.lift_snd]
          dsimp only [truncProj, ChainComplex.ofHom] at h1
          rw [HomologicalComplex.cyclesMap_i] at h1
          exact h1
      | succ k =>
        by_cases h : k + 1 ≤ n + 1
        · have hk : k ≤ n := Nat.le_of_succ_le_succ h
          simp only [h, ↓reduceDIte]
          have h1 := congrArg (fun φ : (s.pt ⟶ truncatedResolutionChain I_C (n + 1)) ↦
            φ.f (k + 1)) hm1
          have h2 := congrArg (fun φ : (s.pt ⟶ pathComplex T) ↦ φ.f (k + 1) ≫ biprod.snd) hm2
          simp only [HomologicalComplex.comp_f, truncProj, truncToPath, ChainComplex.ofHom, h,
            ↓reduceDIte, Category.assoc] at h1 h2
          rw [← cancel_mono (eqToHom (by simp [cocomplex, truncChain, truncObj, hk] :
              (H.truncChain (n + 1)).X (k + 1) = (I_A.cocomplex.X (n + 1 - (k + 1)) ⊞
                I_C.cocomplex.X (n + 1 - (k + 1)))))]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          apply biprod.hom_ext
          · simp only [Category.assoc, biprod.lift_fst]
            have h2' : m.f (k + 1) ≫
                (eqToHom (by simp [cocomplex, truncChain, truncObj, hk]) :
                  (H.truncChain (n + 1)).X (k + 1) ⟶
                    (I_A.cocomplex.X (n + 1 - (k + 1)) ⊞ I_C.cocomplex.X (n + 1 - (k + 1)))) ≫
                (altSign (k + 2) • biprod.fst) ≫
                (eqToHom (by
                  have heq : n + 1 - (k + 1) = n + 2 - (k + 2) := by omega
                  simp [T, truncatedResolutionChain, truncatedResolutionObj,
                    show k + 2 ≤ n + 2 by omega, heq]) :
                  I_A.cocomplex.X (n + 1 - (k + 1)) ⟶ T.X (k + 2)) =
                s.snd.f (k + 1) ≫ biprod.snd := by
              have hb : biprod.desc
                  ((altSign (k + 2) • (eqToHom (by
                    have heq : n + 1 - (k + 1) = n + 2 - (k + 2) := by omega
                    simp [T, truncatedResolutionChain, truncatedResolutionObj,
                      show k + 2 ≤ n + 2 by omega, heq]) :
                    I_A.cocomplex.X (n + 1 - (k + 1)) ⟶ T.X (k + 2))) ≫ biprod.inr)
                  ((altSign (k + 1) • H.t (n + 1 - (k + 1))) ≫
                    (eqToHom (by
                      show I_A.cocomplex.X (n + 1 - (k + 1) + 1) = T.X (k + 1)
                      simp only [T, truncatedResolutionChain, truncatedResolutionObj,
                        show k + 1 ≤ n + 2 by omega, ↓reduceIte]
                      congr 1; omega) :
                      I_A.cocomplex.X (n + 1 - (k + 1) + 1) ⟶ T.X (k + 1)) ≫ biprod.inl) ≫
                  biprod.snd =
                  (altSign (k + 2) • biprod.fst) ≫ (eqToHom (by
                    have heq : n + 1 - (k + 1) = n + 2 - (k + 2) := by omega
                    simp [T, truncatedResolutionChain, truncatedResolutionObj,
                      show k + 2 ≤ n + 2 by omega, heq]) :
                    I_A.cocomplex.X (n + 1 - (k + 1)) ⟶ T.X (k + 2)) := by
                apply biprod.hom_ext' <;> simp
              rw [hb] at h2
              exact h2
            have hmul := congrArg (fun f ↦ altSign (k + 2) • (f ≫ (eqToHom (by
              have heq : n + 2 - (k + 2) = n + 1 - (k + 1) := by omega
              simp [T, truncatedResolutionChain, truncatedResolutionObj,
                show k + 2 ≤ n + 2 by omega, heq]) :
              T.X (k + 2) ⟶ I_A.cocomplex.X (n + 1 - (k + 1))))) h2'
            simpa [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
              altSign_mul_self] using hmul
          · simp only [Category.assoc, biprod.lift_snd]
            have h1' := congrArg (· ≫ (eqToHom (by
              simp [truncatedResolutionChain, truncatedResolutionObj, hk]) :
              (truncatedResolutionChain I_C (n + 1)).X (k + 1) ⟶
                I_C.cocomplex.X (n + 1 - (k + 1)))) h1
            simpa [Category.assoc] using h1'
        · have hk : ¬ k ≤ n := fun hle ↦ h (Nat.succ_le_succ hle)
          simp only [h, ↓reduceDIte]
          exact ((isZero_zero 𝒜).of_iso (eqToIso (by
            simp [truncChain, truncObj, hk]))).eq_of_tgt _ _)

/-- **Strict chain isomorphism `H.truncChain (n + 1) ≅ D_{n+1}(C) ×_{D_{n+2}(A)} P(D_{n+2}(A))`
(`#3920#issuecomment-8040434721`).** -/
def strictFiberIso (n : ℕ) :
    H.truncChain (n + 1) ≅
      pullback (H.connectingChainMap n)
        (pathComplexProj (truncatedResolutionChain I_A (n + 2))) :=
  IsLimit.conePointUniqueUpToIso (H.truncChainIsPullback n) (limit.isLimit _)

@[reassoc (attr := simp)]
theorem strictFiberIso_hom_fst (n : ℕ) :
    (H.strictFiberIso n).hom ≫ pullback.fst _ _ = H.truncProj n :=
  IsLimit.conePointUniqueUpToIso_hom_comp (H.truncChainIsPullback n) (limit.isLimit _)
    WalkingCospan.left

@[reassoc (attr := simp)]
theorem strictFiberIso_hom_snd (n : ℕ) :
    (H.strictFiberIso n).hom ≫ pullback.snd _ _ = H.truncToPath n :=
  IsLimit.conePointUniqueUpToIso_hom_comp (H.truncChainIsPullback n) (limit.isLimit _)
    WalkingCospan.right

/-- **Splitting-change chain homotopy (`#3920#issuecomment-8040434721`).**
If two horseshoe twists `H₁, H₂` for the same injective resolutions `I_A, I_C` differ by a
splitting change `s : ∀ j, I_C^j ⟶ I_A^j` (`t₂^j - t₁^j = s^j ≫ d_A^j - d_C^j ≫ s^{j+1}`),
then `H₂.connectingChainMap n` and `H₁.connectingChainMap n` are chain homotopic via
`H_k = (-1)^k • s^{n+1-k}` (including `k = 0`). -/
def connectingChainMap_homotopy_of_splitting_change
    (H₁ H₂ : HorseshoeData I_A I_C)
    (s : ∀ j : ℕ, I_C.cocomplex.X j ⟶ I_A.cocomplex.X j)
    (hs : ∀ j : ℕ, H₂.t j - H₁.t j =
      s j ≫ I_A.cocomplex.d j (j + 1) - I_C.cocomplex.d j (j + 1) ≫ s (j + 1))
    (n : ℕ) :
    Homotopy (H₂.connectingChainMap n) (H₁.connectingChainMap n) := by
  let step : ∀ i : ℕ, (truncatedResolutionChain I_C (n + 1)).X i ⟶
      (truncatedResolutionChain I_A (n + 2)).X (i + 1) := fun i ↦
    match i with
    | 0 =>
      I_C.cocomplex.iCycles (n + 1) ≫ s (n + 1) ≫
        eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj])
    | k + 1 =>
      if h : k + 1 ≤ n + 1 then
        have h2 : k + 2 ≤ n + 2 := by omega
        eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, h]) ≫
          (altSign (k + 1) • s (n + 1 - (k + 1))) ≫
          eqToHom (by
            have heq : n + 1 - (k + 1) = n + 2 - (k + 2) := by omega
            simp [truncatedResolutionChain, truncatedResolutionObj, h2, heq])
      else 0
  refine
    { hom := fun i j ↦
        if h : i + 1 = j then step i ≫ eqToHom (by rw [h]) else 0
      zero := fun i j hrel ↦ by
        have hne : i + 1 ≠ j := fun heq ↦ hrel (show (ComplexShape.down ℕ).Rel j i from heq)
        simp only [hne, ↓reduceDIte]
      comm := fun i ↦ ?_ }
  cases i with
  | zero =>
    rw [dNext_eq_zero _ 0 (by simp),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp)]
    simp only [Nat.reduceAdd, ↓reduceDIte, eqToHom_refl, Category.comp_id, zero_add]
    rw [← cancel_mono (I_A.cocomplex.iCycles (n + 2)), Preadditive.add_comp, Category.assoc]
    have hdA : (truncatedResolutionChain I_A (n + 2)).d 1 0 = truncatedResolutionD I_A (n + 2) 0 := by
      dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
    rw [hdA]
    dsimp only [connectingChainMap, ChainComplex.ofHom, step, truncatedResolutionD]
    rw [connectingZero_iCycles, connectingZero_iCycles]
    have h2 : 1 ≤ n + 2 := by omega
    simp only [h2, ↓reduceDIte, Category.assoc, eqToHom_refl, Category.id_comp,
      HomologicalComplex.toCycles_i]
    have hsn := congrArg (I_C.cocomplex.iCycles (n + 1) ≫ ·) (hs (n + 1))
    rw [Preadditive.comp_sub, Preadditive.comp_sub, HomologicalComplex.iCycles_d_assoc,
      zero_comp, sub_zero] at hsn
    exact eq_add_of_sub_eq hsn
  | succ k =>
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k by simp),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) by simp)]
    simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
    have hdC : (truncatedResolutionChain I_C (n + 1)).d (k + 1) k =
        truncatedResolutionD I_C (n + 1) k := by
      dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
    have hdA : (truncatedResolutionChain I_A (n + 2)).d (k + 2) (k + 1) =
        truncatedResolutionD I_A (n + 2) (k + 1) := by
      dsimp only [truncatedResolutionChain]; exact ChainComplex.of_d _ _ _
    rw [hdC, hdA]
    by_cases hk : k + 1 ≤ n + 1
    · cases k with
      | zero =>
        dsimp only [connectingChainMap, ChainComplex.ofHom, step, truncatedResolutionD]
        have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have h2 : 2 ≤ n + 2 := by omega
        simp only [h1, h2, ↓reduceDIte, Category.assoc, eqToHom_refl,
          Category.id_comp, HomologicalComplex.toCycles_i_assoc]
        have hsign1 : altSign 1 = -1 := rfl
        rw [hsign1, neg_one_zsmul]
        simp only [Preadditive.neg_comp]
        have hsn := hs n
        have hsub : -H₂.t n - -H₁.t n = I_C.cocomplex.d n (n + 1) ≫ s (n + 1) +
            -(s n ≫ I_A.cocomplex.d n (n + 1)) := by
          have := congrArg Neg.neg hsn
          simpa [sub_eq_add_neg, add_comm] using this
        have htr : ∀ {a b : ℕ} (ha : a = n) (hb : b = n + 1),
            eqToHom (by rw [ha]) ≫ I_A.cocomplex.d a b ≫ eqToHom (by rw [hb]) =
            I_A.cocomplex.d n (n + 1) := by
          rintro _ _ rfl rfl; simp
        have htr' := htr (a := n + 2 - 2) (b := n + 2 - 1) (by omega) (by omega)
        have hsub' := congrArg (fun φ ↦ eqToHom (by simp [truncatedResolutionChain,
          truncatedResolutionObj, h1] :
          (truncatedResolutionChain I_C (n + 1)).X 1 = I_C.cocomplex.X n) ≫ φ ≫
          eqToHom (by
            show I_A.cocomplex.X (n + 1) = (truncatedResolutionChain I_A (n + 2)).X 1
            simp only [truncatedResolutionChain, truncatedResolutionObj,
              show 1 ≤ n + 2 by omega, ↓reduceIte]
            rfl)) hsub
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_add,
          Preadditive.add_comp, Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc] at hsub'
        rw [← htr'] at hsub'
        simpa [Category.assoc] using eq_add_of_sub_eq hsub'
      | succ m =>
        have hle : m + 2 ≤ n + 1 := hk
        have hm1 : m + 1 ≤ n + 1 := by omega
        have ha3 : m + 3 ≤ n + 2 := by omega
        have ha2 : m + 2 ≤ n + 2 := by omega
        dsimp only [connectingChainMap, ChainComplex.ofHom, step, truncatedResolutionD]
        simp only [hle, hm1, ha3, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        have hsm := congrArg (altSign (m + 2) • ·) (hs (n + 1 - (m + 2)))
        rw [smul_sub, smul_sub] at hsm
        have hsign : -altSign (m + 2) = altSign (m + 1) := by
          rw [altSign_succ (m + 1), neg_neg]
        have hsm' : altSign (m + 2) • H₂.t (n + 1 - (m + 2)) -
            altSign (m + 2) • H₁.t (n + 1 - (m + 2)) =
            I_C.cocomplex.d (n + 1 - (m + 2)) (n + 1 - (m + 2) + 1) ≫
              (altSign (m + 1) • s (n + 1 - (m + 2) + 1)) +
            (altSign (m + 2) • s (n + 1 - (m + 2))) ≫
              I_A.cocomplex.d (n + 1 - (m + 2)) (n + 1 - (m + 2) + 1) := by
          rw [hsm, Preadditive.zsmul_comp, Preadditive.comp_zsmul, sub_eq_add_neg,
            ← neg_zsmul, hsign]
          exact add_comm _ _
        have htr : ∀ {a b c : ℕ} (ha : a = n + 1 - (m + 2))
            (hb : b = n + 1 - (m + 2) + 1) (hc : c = n + 1 - (m + 2) + 1),
            altSign (m + 2) • H₂.t (n + 1 - (m + 2)) - altSign (m + 2) • H₁.t (n + 1 - (m + 2)) =
            I_C.cocomplex.d (n + 1 - (m + 2)) c ≫
              (altSign (m + 1) • s c) ≫ eqToHom (by rw [hc]) +
            (altSign (m + 2) • s (n + 1 - (m + 2))) ≫ eqToHom (by rw [ha]) ≫
              I_A.cocomplex.d a b ≫ eqToHom (by rw [hb]) := by
          rintro _ _ _ rfl rfl rfl
          simpa using hsm'
        have htr' := htr (a := n + 2 - (m + 3)) (b := n + 2 - (m + 2))
          (c := n + 1 - (m + 1)) (by omega) (by omega) (by omega)
        have hfinal := congrArg (fun φ ↦
          eqToHom (by simp [truncatedResolutionChain, truncatedResolutionObj, hle] :
            (truncatedResolutionChain I_C (n + 1)).X (m + 2) =
              I_C.cocomplex.X (n + 1 - (m + 2))) ≫ φ ≫
            eqToHom (by
              show I_A.cocomplex.X (n + 1 - (m + 2) + 1) =
                (truncatedResolutionChain I_A (n + 2)).X (m + 2)
              simp only [truncatedResolutionChain, truncatedResolutionObj, ha2, ↓reduceIte]
              congr 1; omega)) htr'
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_add,
          Preadditive.add_comp, Category.assoc, eqToHom_trans] at hfinal
        exact eq_add_of_sub_eq hfinal
    · exact ((isZero_zero 𝒜).of_iso (eqToIso (by
        simp [truncatedResolutionChain, truncatedResolutionObj, hk]))).eq_of_src _ _

/-- **Arbitrary-site `Γ_1` connecting-class formula (`#3920#issuecomment-8040434721`).**
Applying global sections `Γ_1` on any small site `(C, J)` to `H.connectingChainMap n`, the
induced map on `H_0` satisfies `homologyπ 0 ≫ H_0(Γ_1 f) = Γ_1(f_0) ≫ homologyπ 0`, sending any
cocycle class `[z]` to `[t^{n+1}(z)]`. -/
theorem connectingChainMap_globalSections_homologyπ {C : Type v} [SmallCategory.{v} C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    {A B : Sheaf J AddCommGrpCat.{v}} {I_A : InjectiveResolution A} {I_B : InjectiveResolution B}
    (H : HorseshoeData I_A I_B) (n : ℕ) :
    letI := arbitrarySiteGlobalSectionsFunctor_additive J
    let Γ₁ := arbitrarySiteGlobalSectionsFunctor J
    let K_B := (Γ₁.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (truncatedResolutionChain I_B (n + 1))
    let K_A := (Γ₁.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (truncatedResolutionChain I_A (n + 2))
    let fΓ := (Γ₁.mapHomologicalComplex (ComplexShape.down ℕ)).map (H.connectingChainMap n)
    K_B.iCycles 0 ≫ Γ₁.map ((H.connectingChainMap n).f 0) ≫ inv (K_A.iCycles 0) ≫ K_A.homologyπ 0 =
      K_B.homologyπ 0 ≫ HomologicalComplex.homologyMap fΓ 0 := by
  let _ := arbitrarySiteGlobalSectionsFunctor_additive J
  dsimp only
  rw [HomologicalComplex.homologyπ_naturality
    (((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (H.connectingChainMap n)) 0, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (truncatedResolutionChain I_A (n + 2))).iCycles 0),
    Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    HomologicalComplex.cyclesMap_i]
  rfl

end HorseshoeData

end Horseshoe

end HorseshoeConnectingMapAndBC2MovingTest

end

/-! #### Concrete `B(C₂)` site without terminal object and `@Yonoha`'s moving test (`#3920#issuecomment-8040434721`) -/

section BC2Site

/-- One-object groupoid site `B(C₂)` (`#3920#issuecomment-8040434721`): a single object `pt`
with endomorphism group `C₂ = {false, true}` under `xor`. -/
inductive BC2 : Type where
  | pt : BC2

/-- Category structure on `BC2`: `Hom pt pt = Bool` with identity `false` and composition `xor`. -/
instance : SmallCategory.{0} BC2 where
  Hom _ _ := Bool
  id _ := false
  comp f g := xor f g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

end BC2Site

noncomputable section

section BC2MovingTest

/-- `BC2` has **no** terminal object (demonstrating why arbitrary-site `Γ_1` is strictly more
general than `IsTerminal T`). -/
theorem not_hasTerminal_BC2 : ¬ HasTerminal BC2 := by
  intro hT
  have huniq : Subsingleton (BC2.pt ⟶ ⊤_ BC2) := inferInstance
  cases hpt : (⊤_ BC2)
  have heq : (false : BC2.pt ⟶ ⊤_ BC2) = (true : BC2.pt ⟶ ⊤_ BC2) := Subsingleton.elim _ _
  have hne : (false : Bool) ≠ true := by decide
  cases hpt
  exact hne heq

/-- Helper: `BC2` global sections `Γ_1(F)` are canonically isomorphic to `C₂`-invariants
`{ x : F(pt) // F(true) x = x }`. -/
def bc2Invariants (F : Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}) :
    AddSubgroup (F.obj.obj (op BC2.pt)) where
  carrier := { x | F.obj.map (op (true : BC2.pt ⟶ BC2.pt)) x = x }
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := by
    change F.obj.map (op (true : BC2.pt ⟶ BC2.pt)) (a + b) = a + b
    rw [map_add, ha, hb]
  neg_mem' {a} ha := by
    change F.obj.map (op (true : BC2.pt ⟶ BC2.pt)) (-a) = -a
    rw [map_neg, ha]

/-- **Global sections on `B(C₂)` = `C₂`-invariants (`#3920#issuecomment-8040434721`).** -/
def bc2GlobalSectionsEquivInvariants
    (F : Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}) :
    (arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).obj F ≃+
      bc2Invariants F where
  toFun s := ⟨s.app (op BC2.pt) PUnit.unit, s.naturality (op (true : BC2.pt ⟶ BC2.pt)) PUnit.unit⟩
  invFun x :=
    { app := fun U _ ↦ match U with | op BC2.pt => x.1
      naturality := fun {U V} f _ ↦ by
        rcases U with ⟨⟨⟩⟩
        rcases V with ⟨⟨⟩⟩
        rcases Bool.eq_false_or_eq_true (f.unop : Bool) with hf | hf
        · have hf' : f = op (true : BC2.pt ⟶ BC2.pt) := Quiver.Hom.unop_inj hf
          rw [hf']
          exact x.2
        · have hf' : f = 𝟙 (op BC2.pt) := Quiver.Hom.unop_inj hf
          rw [hf', CategoryTheory.Functor.map_id]
          rfl }
  left_inv s := by
    apply DiscretePresheafSection.ext
    funext U p
    rcases U with ⟨⟨⟩⟩
    rcases p with ⟨⟩
    rfl
  right_inv x := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- Helper to build an abelian sheaf on `(BC2, ⊥)` from an abelian group `M` and an involution
`σ : M ⟶ M` (`σ ≫ σ = 𝟙 M`). -/
@[expose] def bc2SheafOfInvolution (M : AddCommGrpCat.{0}) (σ : M ⟶ M) (hσ : σ ≫ σ = 𝟙 M) :
    Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0} where
  obj :=
    { obj := fun _ ↦ M
      map := fun {U V} f ↦ by
        rcases U with ⟨⟨⟩⟩
        rcases V with ⟨⟨⟩⟩
        exact if (f.unop : Bool) then σ else 𝟙 M
      map_id := fun U ↦ by rcases U with ⟨⟨⟩⟩; rfl
      map_comp := fun {U V W} f g ↦ by
        rcases U with ⟨⟨⟩⟩
        rcases V with ⟨⟨⟩⟩
        rcases W with ⟨⟨⟩⟩
        rcases Bool.eq_false_or_eq_true (f.unop : Bool) with hf | hf <;>
          rcases Bool.eq_false_or_eq_true (g.unop : Bool) with hg | hg
        · change (if xor (g.unop : Bool) (f.unop : Bool) then σ else 𝟙 M) =
            (if (f.unop : Bool) then σ else 𝟙 M) ≫ (if (g.unop : Bool) then σ else 𝟙 M)
          simp [hf, hg, hσ]
        · change (if xor (g.unop : Bool) (f.unop : Bool) then σ else 𝟙 M) =
            (if (f.unop : Bool) then σ else 𝟙 M) ≫ (if (g.unop : Bool) then σ else 𝟙 M)
          simp [hf, hg]
        · change (if xor (g.unop : Bool) (f.unop : Bool) then σ else 𝟙 M) =
            (if (f.unop : Bool) then σ else 𝟙 M) ≫ (if (g.unop : Bool) then σ else 𝟙 M)
          simp [hf, hg]
        · change (if xor (g.unop : Bool) (f.unop : Bool) then σ else 𝟙 M) =
            (if (f.unop : Bool) then σ else 𝟙 M) ≫ (if (g.unop : Bool) then σ else 𝟙 M)
          simp [hf, hg] }
  property := Presheaf.isSheaf_bot _

/-- Constant `C₂`-module `ZMod 2` on `B(C₂)`. -/
@[expose] def bc2ConstZMod2 : Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0} :=
  bc2SheafOfInvolution (AddCommGrpCat.of (ZMod 2)) (𝟙 _) (Category.id_comp _)

/-- Sign-action `C₂`-module `(ℤ/4, x ↦ -x)` on `B(C₂)`. -/
@[expose] def bc2SignZMod4 : Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0} :=
  bc2SheafOfInvolution (AddCommGrpCat.of (ZMod 4))
    (AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x : ZMod 4 ↦ -x) (fun a b ↦ neg_add a b)))
    (by ext x; exact neg_neg x)

/-- Trivial-action `C₂`-module `(ℤ/4, id)` on `B(C₂)`. -/
@[expose] def bc2TrivZMod4 : Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0} :=
  bc2SheafOfInvolution (AddCommGrpCat.of (ZMod 4)) (𝟙 _) (Category.id_comp _)

@[expose] def zmod2ToZMod4Hom : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 4) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ (2 * x.val : ZMod 4)
      map_zero' := by decide
      map_add' := by decide }

@[expose] def zmod4ToZMod2Hom : AddCommGrpCat.of (ZMod 4) ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ (x.val : ZMod 2)
      map_zero' := by decide
      map_add' := by decide }

@[expose] def bc2SheafHomOfEquivariant {M N : AddCommGrpCat.{0}} {σM : M ⟶ M} {σN : N ⟶ N}
    {hM : σM ≫ σM = 𝟙 M} {hN : σN ≫ σN = 𝟙 N} (f : M ⟶ N) (hf : σM ≫ f = f ≫ σN) :
    bc2SheafOfInvolution M σM hM ⟶ bc2SheafOfInvolution N σN hN where
  hom :=
    { app := fun _ ↦ f
      naturality := fun {U V} α ↦ by
        rcases U with ⟨⟨⟩⟩
        rcases V with ⟨⟨⟩⟩
        rcases Bool.eq_false_or_eq_true (α.unop : Bool) with hα | hα
        · change (if (α.unop : Bool) then σM else 𝟙 M) ≫ f =
            f ≫ (if (α.unop : Bool) then σN else 𝟙 N)
          simp [hα, hf]
        · change (if (α.unop : Bool) then σM else 𝟙 M) ≫ f =
            f ≫ (if (α.unop : Bool) then σN else 𝟙 N)
          simp [hα] }

/-- The sign-action short exact sequence `0 → C₂ → (ℤ/4, sign) → C₂ → 0` in abelian sheaves on
`B(C₂)` (`#3920#issuecomment-8040434721`). -/
@[expose] def bc2SignSES : ShortComplex (Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}) :=
  ShortComplex.mk
    (X₁ := bc2ConstZMod2) (X₂ := bc2SignZMod4) (X₃ := bc2ConstZMod2)
    (bc2SheafHomOfEquivariant zmod2ToZMod4Hom (by ext x; fin_cases x <;> decide))
    (bc2SheafHomOfEquivariant zmod4ToZMod2Hom (by ext x; fin_cases x <;> decide))
    (by
      ext U (x : ZMod 2)
      rcases U with ⟨⟨⟩⟩
      change (((2 * x.val : ZMod 4).val : ZMod 2) = 0)
      revert x
      decide)

/-- The trivial-action short exact sequence `0 → C₂ → (ℤ/4, triv) → C₂ → 0` in abelian sheaves on
`B(C₂)` (`#3920#issuecomment-8040434721`). -/
@[expose] def bc2TrivSES : ShortComplex (Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}) :=
  ShortComplex.mk
    (X₁ := bc2ConstZMod2) (X₂ := bc2TrivZMod4) (X₃ := bc2ConstZMod2)
    (bc2SheafHomOfEquivariant zmod2ToZMod4Hom (by rw [Category.id_comp, Category.comp_id]))
    (bc2SheafHomOfEquivariant zmod4ToZMod2Hom (by rw [Category.id_comp, Category.comp_id]))
    (by
      ext U (x : ZMod 2)
      rcases U with ⟨⟨⟩⟩
      change (((2 * x.val : ZMod 4).val : ZMod 2) = 0)
      revert x
      decide)

private theorem shortExact_of_bc2_eval
    (S : ShortComplex (Sheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}))
    (hf : Function.Injective (S.f.hom.app (op BC2.pt)))
    (hg : Function.Surjective (S.g.hom.app (op BC2.pt)))
    (hex : ∀ x : S.X₂.obj.obj (op BC2.pt),
      S.g.hom.app (op BC2.pt) x = 0 → ∃ y, S.f.hom.app (op BC2.pt) y = x) :
    S.ShortExact := by
  have hmono : Mono S.f := by
    have : ∀ U, Mono (S.f.hom.app U) := fun U ↦ by
      rcases U with ⟨⟨⟩⟩
      exact (AddCommGrpCat.mono_iff_injective _).2 hf
    have : Mono S.f.hom := NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}).mono_of_mono_map
      (by exact this)
  have hepi : Epi S.g := by
    have : ∀ U, Epi (S.g.hom.app U) := fun U ↦ by
      rcases U with ⟨⟨⟩⟩
      exact (AddCommGrpCat.epi_iff_surjective _).2 hg
    have : Epi S.g.hom := NatTrans.epi_of_epi_app _
    exact (sheafToPresheaf (⊥ : GrothendieckTopology BC2) AddCommGrpCat.{0}).epi_of_epi_map
      (by exact this)
  have hker : IsLimit (KernelFork.ofι S.f S.zero) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun {W} t ht ↦
        have h0 : ∀ w : W.obj.obj (op BC2.pt),
            ∃ y : S.X₁.obj.obj (op BC2.pt),
              S.f.hom.app (op BC2.pt) y = t.hom.app (op BC2.pt) w := fun w ↦ by
          apply hex
          have htw := congrArg (fun φ : (W ⟶ S.X₃) ↦ φ.hom.app (op BC2.pt) w) ht
          exact htw
        let lFun : W.obj.obj (op BC2.pt) → S.X₁.obj.obj (op BC2.pt) :=
          fun w ↦ Classical.choose (h0 w)
        have hl : ∀ w, S.f.hom.app (op BC2.pt) (lFun w) = t.hom.app (op BC2.pt) w :=
          fun w ↦ Classical.choose_spec (h0 w)
        let lHom : W.obj.obj (op BC2.pt) ⟶ S.X₁.obj.obj (op BC2.pt) :=
          AddCommGrpCat.ofHom
            { toFun := lFun
              map_zero' := hf (by rw [hl, map_zero, map_zero])
              map_add' := fun a b ↦ hf (by rw [hl, map_add, map_add, hl, hl]) }
        { hom :=
            { app := fun U ↦ match U with | op BC2.pt => lHom
              naturality := fun {U V} α ↦ by
                rcases U with ⟨⟨⟩⟩
                rcases V with ⟨⟨⟩⟩
                ext w
                apply hf
                have hnatF := ConcreteCategory.congr_hom (S.f.hom.naturality α) (lFun w)
                have hnatT := ConcreteCategory.congr_hom (t.hom.naturality α) w
                change S.f.hom.app (op BC2.pt) (lFun (W.obj.map α w)) =
                  S.f.hom.app (op BC2.pt) (S.X₁.obj.map α (lFun w))
                rw [hl]
                change t.hom.app (op BC2.pt) (W.obj.map α w) =
                  (S.X₁.obj.map α ≫ S.f.hom.app (op BC2.pt)) (lFun w)
                rw [hnatF]
                change t.hom.app (op BC2.pt) (W.obj.map α w) =
                  S.X₂.obj.map α (S.f.hom.app (op BC2.pt) (lFun w))
                rw [hl]
                exact hnatT } })
      (fun {W} t ht ↦ by
        ext U w
        rcases U with ⟨⟨⟩⟩
        exact Classical.choose_spec (hex (t.hom.app (op BC2.pt) w)
          (congrArg (fun φ : (W ⟶ S.X₃) ↦ φ.hom.app (op BC2.pt) w) ht)))
      (fun {W} t ht m hm ↦ (cancel_mono S.f).1 (by
        rw [hm]
        ext U w
        rcases U with ⟨⟨⟩⟩
        exact (Classical.choose_spec (hex (t.hom.app (op BC2.pt) w)
          (congrArg (fun φ : (W ⟶ S.X₃) ↦ φ.hom.app (op BC2.pt) w) ht))).symm))
  exact
    { exact := S.exact_of_f_is_kernel hker
      mono_f := hmono
      epi_g := hepi }

/-- `bc2SignSES` is a short exact sequence in `Sheaf ⊥ AddCommGrpCat.{0}`. -/
theorem shortExact_bc2SignSES : bc2SignSES.ShortExact :=
  shortExact_of_bc2_eval bc2SignSES
    (by change Function.Injective (fun x : ZMod 2 ↦ (2 * x.val : ZMod 4))
        exact show ∀ a b : ZMod 2, (2 * a.val : ZMod 4) = (2 * b.val : ZMod 4) → a = b by decide)
    (by change Function.Surjective (fun x : ZMod 4 ↦ (x.val : ZMod 2))
        exact show ∀ y : ZMod 2, ∃ x : ZMod 4, (x.val : ZMod 2) = y by decide)
    (by change ∀ x : ZMod 4, (x.val : ZMod 2) = 0 → ∃ y : ZMod 2, (2 * y.val : ZMod 4) = x
        decide)

/-- `bc2TrivSES` is a short exact sequence in `Sheaf ⊥ AddCommGrpCat.{0}`. -/
theorem shortExact_bc2TrivSES : bc2TrivSES.ShortExact :=
  shortExact_of_bc2_eval bc2TrivSES
    (by change Function.Injective (fun x : ZMod 2 ↦ (2 * x.val : ZMod 4))
        exact show ∀ a b : ZMod 2, (2 * a.val : ZMod 4) = (2 * b.val : ZMod 4) → a = b by decide)
    (by change Function.Surjective (fun x : ZMod 4 ↦ (x.val : ZMod 2))
        exact show ∀ y : ZMod 2, ∃ x : ZMod 4, (x.val : ZMod 2) = y by decide)
    (by change ∀ x : ZMod 4, (x.val : ZMod 2) = 0 → ∃ y : ZMod 2, (2 * y.val : ZMod 4) = x
        decide)

/-- The nontrivial global section `1 ∈ H⁰(B(C₂); C₂)` corresponding to `1 ∈ ZMod 2`. -/
def bc2ConstZMod2OneH0 : Sheaf.H bc2ConstZMod2 0 :=
  ((sheafCohomologyZeroIsoArbitraryGlobalSections (⊥ : GrothendieckTopology BC2)).app
    bc2ConstZMod2).inv
    ((bc2GlobalSectionsEquivInvariants bc2ConstZMod2).symm ⟨(1 : ZMod 2), rfl⟩)

/-- **Literal-fibre obstruction for the sign action (`#3920#issuecomment-8040434721`).**
Over `1 ∈ ZMod 2`, the literal fibre `{1, 3} ⊂ ZMod 4` contains **no** `C₂`-invariant element for
the sign action `x ↦ -x`. -/
theorem bc2SignSES_no_equivariant_section_over_one :
    ¬ ∃ x : ZMod 4, -x = x ∧ (x.val : ZMod 2) = 1 := by
  decide

/-- **Moving test (sign action): `δ⁰(1) ≠ 0` in `H¹(B(C₂); C₂)` (`#3920#issuecomment-8040434721`).**
For `0 → C₂ → (ℤ/4, sign) → C₂ → 0`, the connecting homomorphism `δ⁰ : H⁰(C₂) ⟶ H¹(C₂)` sends
`1` to a **nonzero** cohomology class. -/
theorem bc2SignSES_connecting_nonzero :
    Sheaf.H.δ shortExact_bc2SignSES 0 1 rfl bc2ConstZMod2OneH0 ≠ 0 := by
  intro h0
  have hex := (sheafCohomologyDeltaFunctor (⊥ : GrothendieckTopology BC2)).exact_g_δ 0
    shortExact_bc2SignSES
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 hex bc2ConstZMod2OneH0 h0
  let e := sheafCohomologyZeroIsoArbitraryGlobalSections (⊥ : GrothendieckTopology BC2)
  have hnat := ConcreteCategory.congr_hom (e.hom.naturality bc2SignSES.g) y
  have hy' : (e.hom.app bc2ConstZMod2)
      (((sheafCohomologyDeltaFunctor (⊥ : GrothendieckTopology BC2)).obj 0).map
        bc2SignSES.g y) =
      (bc2GlobalSectionsEquivInvariants bc2ConstZMod2).symm ⟨(1 : ZMod 2), rfl⟩ := by
    rw [show ((sheafCohomologyDeltaFunctor (⊥ : GrothendieckTopology BC2)).obj 0).map
      bc2SignSES.g y = bc2ConstZMod2OneH0 from hy]
    dsimp only [bc2ConstZMod2OneH0, e]
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app bc2ConstZMod2) _
  change (e.hom.app bc2ConstZMod2)
      (((sheafCohomologyDeltaFunctor (⊥ : GrothendieckTopology BC2)).obj 0).map
        bc2SignSES.g y) =
      (arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).map bc2SignSES.g
        ((e.hom.app bc2SignZMod4) y) at hnat
  rw [hnat] at hy'
  let s := (e.hom.app bc2SignZMod4) y
  let xinv := bc2GlobalSectionsEquivInvariants bc2SignZMod4 s
  apply bc2SignSES_no_equivariant_section_over_one
  refine ⟨xinv.1, xinv.2, ?_⟩
  have happ := congrArg (fun t ↦ (bc2GlobalSectionsEquivInvariants bc2ConstZMod2 t).1) hy'
  rw [AddEquiv.apply_symm_apply] at happ
  exact happ

/-- **`H¹(B(C₂); C₂)` is nontrivial (`#3920#issuecomment-8040434721`).** -/
theorem bc2_H1_nontrivial : Nontrivial (Sheaf.H bc2ConstZMod2 1) :=
  ⟨⟨Sheaf.H.δ shortExact_bc2SignSES 0 1 rfl bc2ConstZMod2OneH0, 0,
    bc2SignSES_connecting_nonzero⟩⟩

/-- **Moving test (trivial action): equivariant sections in the literal fibre `{1, 3}`.** -/
theorem bc2TrivSES_equivariant_sections_over_one :
    ((1 : ZMod 4).val : ZMod 2) = 1 ∧ ((3 : ZMod 4).val : ZMod 2) = 1 := by
  decide

/-- **Moving test (trivial action): `δ⁰ = 0` (`#3920#issuecomment-8040434721`).**
Changing ONLY the `C₂`-action on the middle term `ℤ/4` from sign to trivial makes the connecting
homomorphism `δ⁰ : H⁰(C₂) ⟶ H¹(C₂)` identically zero. -/
theorem bc2TrivSES_connecting_zero (z : Sheaf.H bc2ConstZMod2 0) :
    Sheaf.H.δ shortExact_bc2TrivSES 0 1 rfl z = 0 := by
  let e := sheafCohomologyZeroIsoArbitraryGlobalSections (⊥ : GrothendieckTopology BC2)
  let c : ZMod 2 := (bc2GlobalSectionsEquivInvariants bc2ConstZMod2 (e.hom.app bc2ConstZMod2 z)).1
  have hex : ∃ x : ZMod 4, (x.val : ZMod 2) = c :=
    (show ∀ t : ZMod 2, ∃ x : ZMod 4, (x.val : ZMod 2) = t by decide) c
  obtain ⟨x, hx⟩ := hex
  let s : (arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology BC2)).obj bc2TrivZMod4 :=
    (bc2GlobalSectionsEquivInvariants bc2TrivZMod4).symm ⟨x, rfl⟩
  let y : Sheaf.H bc2TrivZMod4 0 := (e.inv.app bc2TrivZMod4) s
  have hgy : (Sheaf.functorH (⊥ : GrothendieckTopology BC2) 0).map bc2TrivSES.g y = z := by
    apply (AddCommGrpCat.mono_iff_injective (e.hom.app bc2ConstZMod2)).1 inferInstance
    have hnat := ConcreteCategory.congr_hom (e.hom.naturality bc2TrivSES.g) y
    change (e.hom.app bc2ConstZMod2) ((Sheaf.functorH _ 0).map bc2TrivSES.g y) =
      (arbitrarySiteGlobalSectionsFunctor _).map bc2TrivSES.g (e.hom.app bc2TrivZMod4 y) at hnat
    rw [hnat]
    have hinv : e.hom.app bc2TrivZMod4 y = s :=
      ConcreteCategory.congr_hom (e.inv_hom_id_app bc2TrivZMod4) s
    rw [hinv]
    apply (bc2GlobalSectionsEquivInvariants bc2ConstZMod2).injective
    exact Subtype.ext hx
  have hcomp := ConcreteCategory.congr_hom
    ((sheafCohomologyDeltaFunctor (⊥ : GrothendieckTopology BC2)).g_comp_δ 0
      shortExact_bc2TrivSES) y
  change Sheaf.H.δ shortExact_bc2TrivSES 0 1 rfl
      ((Sheaf.functorH (⊥ : GrothendieckTopology BC2) 0).map bc2TrivSES.g y) = 0 at hcomp
  rw [hgy] at hcomp
  exact hcomp

end BC2MovingTest

end

end HigherToposTheory.ClassicalSheafCohomologyComplete
