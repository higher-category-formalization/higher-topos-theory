module

public import HigherToposTheory.Chapter1.SimplicialGroupFibrations
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Embedding.TruncLE
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Simplicial abelian mapping groups of chain complexes and Moore boundaries (HTT 4.4.5.1 input)

Constructs the natural simplicial abelian mapping group between integer-indexed chain complexes via
negation reindexing to cochain complexes, canonical nonpositive truncation at degree zero of the
cochain `HomComplex`, and the Dold–Kan functor `Γ` on `AddCommGrpCat`
(prerequisite for [HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321),
April 9, 2017, printed p. 303; Hub `#4068`):

1. **Negation reindexing (`negToCochain`, `negToCochainHomAddEquiv`, `negToCochainHomotopyEquiv`)**:
   reindexes `C : ChainComplex V ℤ` in any preadditive category `V` (in particular
   `V = ModuleCat.{v} R` over a commutative ring `R`) by `n ↦ -n` to `CochainComplex V ℤ`,
   inducing an additive equivalence on morphisms and an equivalence of chain homotopies.
2. **Good truncation of `HomComplex` and Dold–Kan mapping object (`truncatedHomChainComplex`,
   `mappingSimplicialAbelianGroup`, `kanComplex_mappingSimplicialSet`)**:
   applies `(ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat).obj` to
   `CochainComplex.HomComplex (negToCochain C) (negToCochain D)` so degree `0` is the cocycle
   group `Z⁰ Hom^•` and degree `n + 1` is `Hom^{-(n + 1)}`, then applies
   `CategoryTheory.Abelian.DoldKan.Γ` to obtain `A_{C, D} : SimplicialObject AddCommGrpCat` whose
   underlying simplicial set is a `KanComplex` via `SSet.kanComplex_of_map_add`.
3. **Exact degree-zero additive equivalence and pre- and postcomposition naturality
   (`mooreZeroInclusion`, `vertexAddEquivHom`, `vertexAddEquivHom_precomp`,
   `vertexAddEquivHom_postcomp`)**:
   combines the inverse of the canonical degree-zero Moore subobject inclusion (`objX A 0 = ⊤`),
   the Dold–Kan counit isomorphism `N(Γ(T)) ≅ T`, `truncLE'XIsoCycles`, kernel-fork uniqueness
   between `cycles 0` and `HomComplex.Cocycle _ _ 0`, `Cocycle.equivHom`, and negation reindexing
   into an explicit additive equivalence `A_{C, D}_0 ≃+ (C ⟶ D)` commuting with pre- and
   postcomposition by chain maps.
4. **Degree-one-to-zero normalized Moore boundary (`mooreBoundaryToVertices`,
   `vertexAddEquivHom_mooreBoundaryToVertices`,
   `map_range_mooreBoundaryToVertices_eq_nullHomotopicSubgroup`)**:
   transports `(N A_{C, D}).d 1 0 ≫ (objX A_{C, D} 0).arrow` across the Dold–Kan counit square and
   `truncLE'_d_eq_toCycles` / `toCycles_i` to `HomComplex.δ (-1) 0`, identifying its image under
   `vertexAddEquivHom` with the subgroup `nullHomotopicSubgroup C D` of chain maps homotopic to `0`
   (and providing explicit boundary witnesses from `Homotopy f₁ f₂` together with naturality under
   pre- and postcomposition and specialization to `BoundedFiniteFreeChainComplex R`).
-/

@[expose] public section

open CategoryTheory Category Limits Opposite Preadditive
open scoped Simplicial

universe v u

namespace HigherToposTheory.ChainComplexMappingGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Bounded finite-free chain complexes over a commutative ring -/

/-- A chain complex indexed by `ℤ` is bounded if it vanishes below some lower bound `a` and above
some upper bound `b`. -/
abbrev IsBoundedChainComplex {V : Type u} [Category.{v} V] [HasZeroMorphisms V]
    (C : ChainComplex V ℤ) : Prop :=
  ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (C.X i)

/-- An integer-indexed chain complex of `R`-modules is bounded finite-free if it is bounded and
each degree is a finite free `R`-module. -/
structure IsBoundedFiniteFreeChainComplex {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{v} R) ℤ) : Prop where
  isBounded : IsBoundedChainComplex C
  free : ∀ i : ℤ, Module.Free R (C.X i)
  finite : ∀ i : ℤ, Module.Finite R (C.X i)

/-- Bundled bounded finite-free integer-indexed chain complex of `R`-modules. -/
structure BoundedFiniteFreeChainComplex (R : Type u) [CommRing R] where
  complex : ChainComplex (ModuleCat.{v} R) ℤ
  isBoundedFiniteFree : IsBoundedFiniteFreeChainComplex complex

/-! ### Section 2: Negation reindexing `ChainComplex V ℤ ⥤ CochainComplex V ℤ` -/

section NegationReindexing

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- Negation reindexing `n ↦ -n` sending an integer-indexed chain complex `C` to a cochain
complex `F` with `F.X p = C.X (-p)` and `F.d p q = C.d (-p) (-q)`. -/
abbrev negToCochain (C : ChainComplex V ℤ) : CochainComplex V ℤ where
  X p := C.X (-p)
  d p q := C.d (-p) (-q)
  shape p q hpq := C.shape (-p) (-q) (by
    simp only [ComplexShape.up_Rel, ComplexShape.down_Rel] at hpq ⊢
    lia)
  d_comp_d' p q r _ _ := C.d_comp_d (-p) (-q) (-r)

/-- Action of negation reindexing on morphisms of chain complexes. -/
def negToCochainMap {C D : ChainComplex V ℤ} (f : C ⟶ D) :
    negToCochain C ⟶ negToCochain D where
  f p := f.f (-p)
  comm' p q _ := f.comm (-p) (-q)

@[simp]
theorem negToCochainMap_f {C D : ChainComplex V ℤ} (f : C ⟶ D) (p : ℤ) :
    (negToCochainMap f).f p = f.f (-p) := by
  rfl

@[simp]
theorem negToCochainMap_id (C : ChainComplex V ℤ) :
    negToCochainMap (𝟙 C) = 𝟙 (negToCochain C) := by
  ext p
  rfl

@[simp]
theorem negToCochainMap_comp {C D E : ChainComplex V ℤ} (f : C ⟶ D) (g : D ⟶ E) :
    negToCochainMap (f ≫ g) = negToCochainMap f ≫ negToCochainMap g := by
  ext p
  rfl

@[simp]
theorem negToCochainMap_zero (C D : ChainComplex V ℤ) :
    negToCochainMap (0 : C ⟶ D) = 0 := by
  ext p
  rfl

@[simp]
theorem negToCochainMap_add {C D : ChainComplex V ℤ} (f g : C ⟶ D) :
    negToCochainMap (f + g) = negToCochainMap f + negToCochainMap g := by
  ext p
  rfl

@[simp]
theorem negToCochainMap_neg {C D : ChainComplex V ℤ} (f : C ⟶ D) :
    negToCochainMap (-f) = -negToCochainMap f := by
  ext p
  rfl

@[simp]
theorem negToCochainMap_sub {C D : ChainComplex V ℤ} (f g : C ⟶ D) :
    negToCochainMap (f - g) = negToCochainMap f - negToCochainMap g := by
  ext p
  rfl

/-- Negation reindexing as a functor `ChainComplex V ℤ ⥤ CochainComplex V ℤ`. -/
def negToCochainFunctor : ChainComplex V ℤ ⥤ CochainComplex V ℤ where
  obj := negToCochain
  map := negToCochainMap
  map_id := negToCochainMap_id
  map_comp := negToCochainMap_comp

omit [Preadditive V] in
private theorem conj_eqToHom_family {X Y : ℤ → V} (g : ∀ k : ℤ, X k ⟶ Y k)
    {a b : ℤ} (hab : a = b) :
    eqToHom (congrArg X hab.symm) ≫ g a ≫ eqToHom (congrArg Y hab) = g b := by
  subst hab
  simp

omit [Preadditive V] in
private theorem eqToHom_comp_hom_left {X Y : ℤ → V} (g : ∀ i j : ℤ, X i ⟶ Y j)
    {i₁ i₂ : ℤ} (j : ℤ) (hi : i₁ = i₂) :
    eqToHom (congrArg X hi) ≫ g i₂ j = g i₁ j := by
  subst hi
  simp

omit [Preadditive V] in
private theorem hom_comp_eqToHom_right {X Y : ℤ → V} (g : ∀ i j : ℤ, X i ⟶ Y j)
    (i : ℤ) {j₁ j₂ : ℤ} (hj : j₁ = j₂) :
    g i j₁ ≫ eqToHom (congrArg Y hj) = g i j₂ := by
  subst hj
  simp

omit [Preadditive V] in
private theorem conj_eqToHom_two {X Y : ℤ → V} (g : ∀ i j : ℤ, X i ⟶ Y j)
    {i₁ i₂ j₁ j₂ : ℤ} (hi : i₁ = i₂) (hj : j₁ = j₂) :
    eqToHom (congrArg X hi.symm) ≫ g i₁ j₁ ≫ eqToHom (congrArg Y hj) = g i₂ j₂ := by
  subst hi hj
  simp

/-- Inverse morphism map from `negToCochain C ⟶ negToCochain D` back to `C ⟶ D`. -/
def cochainHomToChain {C D : ChainComplex V ℤ}
    (φ : negToCochain C ⟶ negToCochain D) : C ⟶ D where
  f n := eqToHom (congrArg C.X (neg_neg n).symm) ≫ φ.f (-n) ≫
    eqToHom (congrArg D.X (neg_neg n))
  comm' i j _ := by
    have hcomm : φ.f (-i) ≫ D.d (- -i) (- -j) = C.d (- -i) (- -j) ≫ φ.f (-j) :=
      φ.comm (-i) (-j)
    have hD : D.d i j = eqToHom (congrArg D.X (neg_neg i).symm) ≫ D.d (- -i) (- -j) ≫
        eqToHom (congrArg D.X (neg_neg j)) :=
      (conj_eqToHom_two D.d (neg_neg i) (neg_neg j)).symm
    have hC : C.d i j = eqToHom (congrArg C.X (neg_neg i).symm) ≫ C.d (- -i) (- -j) ≫
        eqToHom (congrArg C.X (neg_neg j)) :=
      (conj_eqToHom_two C.d (neg_neg i) (neg_neg j)).symm
    change (eqToHom (congrArg C.X (neg_neg i).symm) ≫ φ.f (-i) ≫
        eqToHom (congrArg D.X (neg_neg i))) ≫ D.d i j =
      C.d i j ≫ (eqToHom (congrArg C.X (neg_neg j).symm) ≫ φ.f (-j) ≫
        eqToHom (congrArg D.X (neg_neg j)))
    rw [hD, hC]
    simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
    rw [← assoc (φ.f (-i)), hcomm, assoc]

@[simp]
theorem cochainHomToChain_negToCochainMap {C D : ChainComplex V ℤ} (f : C ⟶ D) :
    cochainHomToChain (negToCochainMap f) = f := by
  ext n
  exact conj_eqToHom_family f.f (neg_neg n)

@[simp]
theorem negToCochainMap_cochainHomToChain {C D : ChainComplex V ℤ}
    (φ : negToCochain C ⟶ negToCochain D) :
    negToCochainMap (cochainHomToChain φ) = φ := by
  ext p
  exact conj_eqToHom_family φ.f (neg_neg p)

/-- Additive equivalence `(C ⟶ D) ≃+ (negToCochain C ⟶ negToCochain D)` induced by negation
reindexing. -/
def negToCochainHomAddEquiv (C D : ChainComplex V ℤ) :
    (C ⟶ D) ≃+ (negToCochain C ⟶ negToCochain D) where
  toFun := negToCochainMap
  invFun := cochainHomToChain
  left_inv := cochainHomToChain_negToCochainMap
  right_inv := negToCochainMap_cochainHomToChain
  map_add' := negToCochainMap_add

/-- Transport of a chain homotopy `Homotopy f₁ f₂` to a cochain homotopy
`Homotopy (negToCochainMap f₁) (negToCochainMap f₂)`. -/
def negToCochainHomotopy {C D : ChainComplex V ℤ} {f₁ f₂ : C ⟶ D}
    (h : Homotopy f₁ f₂) : Homotopy (negToCochainMap f₁) (negToCochainMap f₂) where
  hom p q := h.hom (-p) (-q)
  zero p q hpq := h.zero (-p) (-q) (by
    simp only [ComplexShape.up_Rel, ComplexShape.down_Rel] at hpq ⊢
    lia)
  comm p := by
    let k : ∀ p q : ℤ, (negToCochain C).X p ⟶ (negToCochain D).X q :=
      fun p q ↦ h.hom (-p) (-q)
    have hc := h.comm (-p)
    have hd1 : dNext (-p) h.hom = C.d (-p) (-(p + 1)) ≫ h.hom (-(p + 1)) (-p) :=
      dNext_eq h.hom (show (ComplexShape.down ℤ).Rel (-p) (-(p + 1)) by
        simp only [ComplexShape.down_Rel]; lia)
    have hp1 : prevD (-p) h.hom = h.hom (-p) (-(p - 1)) ≫ D.d (-(p - 1)) (-p) :=
      prevD_eq h.hom (show (ComplexShape.down ℤ).Rel (-(p - 1)) (-p) by
        simp only [ComplexShape.down_Rel]; lia)
    have hd2 : dNext p k = (negToCochain C).d p (p + 1) ≫ k (p + 1) p :=
      dNext_eq k (show (ComplexShape.up ℤ).Rel p (p + 1) by simp)
    have hp2 : prevD p k = k p (p - 1) ≫ (negToCochain D).d (p - 1) p :=
      prevD_eq k (show (ComplexShape.up ℤ).Rel (p - 1) p by simp)
    change (negToCochainMap f₁).f p = dNext p k + prevD p k + (negToCochainMap f₂).f p
    rw [hd2, hp2]
    dsimp only [negToCochainMap, negToCochain, k]
    rw [← hd1, ← hp1, hc]

/-- Inverse transport of a cochain homotopy
`Homotopy (negToCochainMap f₁) (negToCochainMap f₂)` back to `Homotopy f₁ f₂`. -/
def cochainHomotopyToChain {C D : ChainComplex V ℤ} {f₁ f₂ : C ⟶ D}
    (ho : Homotopy (negToCochainMap f₁) (negToCochainMap f₂)) : Homotopy f₁ f₂ where
  hom i j := eqToHom (congrArg C.X (neg_neg i).symm) ≫ ho.hom (-i) (-j) ≫
    eqToHom (congrArg D.X (neg_neg j))
  zero i j hij := by
    have hz : ho.hom (-i) (-j) = 0 := ho.zero (-i) (-j) (by
      simp only [ComplexShape.down_Rel, ComplexShape.up_Rel] at hij ⊢
      lia)
    rw [hz, zero_comp, comp_zero]
  comm n := by
    have hc := ho.comm (-n)
    dsimp only [negToCochainMap] at hc
    have hd1 : dNext (-n) ho.hom = C.d (- -n) (-(-n + 1)) ≫ ho.hom (-n + 1) (-n) :=
      dNext_eq ho.hom (show (ComplexShape.up ℤ).Rel (-n) (-n + 1) by simp)
    have hp1 : prevD (-n) ho.hom = ho.hom (-n) (-n - 1) ≫ D.d (-(-n - 1)) (- -n) :=
      prevD_eq ho.hom (show (ComplexShape.up ℤ).Rel (-n - 1) (-n) by simp)
    rw [hd1, hp1] at hc
    let k : ∀ i j : ℤ, C.X i ⟶ D.X j := fun i j ↦
      eqToHom (congrArg C.X (neg_neg i).symm) ≫ ho.hom (-i) (-j) ≫
        eqToHom (congrArg D.X (neg_neg j))
    have hd2 : dNext n k = C.d n (n - 1) ≫ k (n - 1) n :=
      dNext_eq k (show (ComplexShape.down ℤ).Rel n (n - 1) by simp)
    have hp2 : prevD n k = k n (n + 1) ≫ D.d (n + 1) n :=
      prevD_eq k (show (ComplexShape.down ℤ).Rel (n + 1) n by simp)
    have hEqF1 : f₁.f n = eqToHom (congrArg C.X (neg_neg n).symm) ≫ f₁.f (- -n) ≫
        eqToHom (congrArg D.X (neg_neg n)) :=
      (conj_eqToHom_family f₁.f (neg_neg n)).symm
    have hEqF2 : eqToHom (congrArg C.X (neg_neg n).symm) ≫ f₂.f (- -n) ≫
        eqToHom (congrArg D.X (neg_neg n)) = f₂.f n :=
      conj_eqToHom_family f₂.f (neg_neg n)
    have hSub1 : -(n - 1) = -n + 1 := by lia
    have hSub2 : -(n + 1) = -n - 1 := by lia
    have hEqD : eqToHom (congrArg C.X (neg_neg n).symm) ≫
        (C.d (- -n) (-(-n + 1)) ≫ ho.hom (-n + 1) (-n)) ≫
        eqToHom (congrArg D.X (neg_neg n)) = dNext n k := by
      rw [hd2]
      dsimp only [k]
      have hCd : C.d n (n - 1) = eqToHom (congrArg C.X (neg_neg n).symm) ≫
          C.d (- -n) (-(-n + 1)) ≫
          eqToHom (congrArg C.X ((congrArg Neg.neg hSub1).symm.trans (neg_neg (n - 1)))) :=
        (conj_eqToHom_two C.d (neg_neg n)
          ((congrArg Neg.neg hSub1).symm.trans (neg_neg (n - 1)))).symm
      have hHo : eqToHom (congrArg (negToCochain C).X hSub1.symm) ≫ ho.hom (-(n - 1)) (-n) =
          ho.hom (-n + 1) (-n) :=
        eqToHom_comp_hom_left (X := (negToCochain C).X) (Y := (negToCochain D).X)
          ho.hom (-n) hSub1.symm
      rw [hCd]
      simp only [assoc, eqToHom_trans_assoc]
      congr 1
      congr 1
      rw [← assoc, hHo]
    have hEqP : eqToHom (congrArg C.X (neg_neg n).symm) ≫
        (ho.hom (-n) (-n - 1) ≫ D.d (-(-n - 1)) (- -n)) ≫
        eqToHom (congrArg D.X (neg_neg n)) = prevD n k := by
      rw [hp2]
      dsimp only [k]
      have hDd : D.d (n + 1) n =
          eqToHom (congrArg D.X ((congrArg Neg.neg hSub2).symm.trans (neg_neg (n + 1))).symm) ≫
          D.d (-(-n - 1)) (- -n) ≫ eqToHom (congrArg D.X (neg_neg n)) :=
        (conj_eqToHom_two D.d
          ((congrArg Neg.neg hSub2).symm.trans (neg_neg (n + 1))) (neg_neg n)).symm
      have hHo : ho.hom (-n) (-(n + 1)) ≫
          eqToHom (congrArg (negToCochain D).X hSub2) =
          ho.hom (-n) (-n - 1) :=
        hom_comp_eqToHom_right (X := (negToCochain C).X) (Y := (negToCochain D).X)
          ho.hom (-n) hSub2
      rw [hDd]
      simp only [assoc]
      congr 1
      rw [← hHo]
      simp only [assoc, eqToHom_trans_assoc]
    change f₁.f n = dNext n k + prevD n k + f₂.f n
    rw [hEqF1, hc]
    simp only [comp_add, add_comp]
    rw [hEqD, hEqP, hEqF2]

/-- Equivalence of chain homotopies `Homotopy f₁ f₂ ≃ Homotopy (negToCochainMap f₁) (negToCochainMap f₂)`. -/
def negToCochainHomotopyEquiv {C D : ChainComplex V ℤ} (f₁ f₂ : C ⟶ D) :
    Homotopy f₁ f₂ ≃ Homotopy (negToCochainMap f₁) (negToCochainMap f₂) where
  toFun := negToCochainHomotopy
  invFun := cochainHomotopyToChain
  left_inv h := by
    ext i j
    exact conj_eqToHom_two h.hom (neg_neg i) (neg_neg j)
  right_inv ho := by
    ext p q
    exact conj_eqToHom_two (X := fun a ↦ C.X (-a)) (Y := fun b ↦ D.X (-b))
      ho.hom (neg_neg p) (neg_neg q)

end NegationReindexing

/-! ### Section 3: Untruncated Hom cochain complex and good truncation `T_{C, D}` at zero -/

section TruncatedHomComplex

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- Untruncated cochain `HomComplex` of the negation-reindexed chain complexes `C` and `D`. -/
abbrev homCochainComplex (C D : ChainComplex V ℤ) : CochainComplex AddCommGrpCat.{v} ℤ :=
  CochainComplex.HomComplex (negToCochain C) (negToCochain D)

/-- Precomposition cochain map `homCochainComplex C D ⟶ homCochainComplex C' D` induced by a
chain map `f : C' ⟶ C`. -/
def homCochainPrecomp {C' C : ChainComplex V ℤ} (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    homCochainComplex C D ⟶ homCochainComplex C' D where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦
        (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap f)).comp z (zero_add n)
      map_zero' := CochainComplex.HomComplex.Cochain.comp_zero _ _
      map_add' := fun z₁ z₂ ↦ CochainComplex.HomComplex.Cochain.comp_add _ z₁ z₂ _ }
  comm' n m _ := by
    ext z
    exact CochainComplex.HomComplex.δ_ofHom_comp (negToCochainMap f) z m

/-- Postcomposition cochain map `homCochainComplex C D ⟶ homCochainComplex C D'` induced by a
chain map `g : D ⟶ D'`. -/
def homCochainPostcomp (C : ChainComplex V ℤ) {D D' : ChainComplex V ℤ} (g : D ⟶ D') :
    homCochainComplex C D ⟶ homCochainComplex C D' where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦
        z.comp (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap g)) (add_zero n)
      map_zero' := CochainComplex.HomComplex.Cochain.zero_comp _ _
      map_add' := fun z₁ z₂ ↦ CochainComplex.HomComplex.Cochain.add_comp z₁ z₂ _ _ }
  comm' n m _ := by
    ext z
    exact CochainComplex.HomComplex.δ_comp_ofHom z (negToCochainMap g) m

@[simp]
theorem homCochainPrecomp_id (C D : ChainComplex V ℤ) :
    homCochainPrecomp (𝟙 C) D = 𝟙 (homCochainComplex C D) := by
  ext n z
  change (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (𝟙 C))).comp z (zero_add n) = z
  rw [negToCochainMap_id, CochainComplex.HomComplex.Cochain.id_comp]

@[simp]
theorem homCochainPrecomp_comp {C'' C' C : ChainComplex V ℤ}
    (f' : C'' ⟶ C') (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    homCochainPrecomp (f' ≫ f) D = homCochainPrecomp f D ≫ homCochainPrecomp f' D := by
  ext n z
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  simp [homCochainPrecomp,
    CochainComplex.HomComplex.Cochain.comp_v _ _ _ p p q (add_zero p) hpq]

@[simp]
theorem homCochainPostcomp_id (C D : ChainComplex V ℤ) :
    homCochainPostcomp C (𝟙 D) = 𝟙 (homCochainComplex C D) := by
  ext n z
  change z.comp (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (𝟙 D))) (add_zero n) = z
  rw [negToCochainMap_id, CochainComplex.HomComplex.Cochain.comp_id]

@[simp]
theorem homCochainPostcomp_comp (C : ChainComplex V ℤ) {D D' D'' : ChainComplex V ℤ}
    (g : D ⟶ D') (g' : D' ⟶ D'') :
    homCochainPostcomp C (g ≫ g') = homCochainPostcomp C g ≫ homCochainPostcomp C g' := by
  ext n z
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  simp [homCochainPostcomp,
    CochainComplex.HomComplex.Cochain.comp_v _ _ _ p q q hpq (add_zero q)]

theorem homCochainPrecomp_postcomp {C' C D D' : ChainComplex V ℤ}
    (f : C' ⟶ C) (g : D ⟶ D') :
    homCochainPrecomp f D ≫ homCochainPostcomp C' g =
      homCochainPostcomp C g ≫ homCochainPrecomp f D' := by
  ext n z
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  change (((CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap f)).comp z
      (zero_add n)).comp (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap g))
      (add_zero n)).v p q hpq =
    ((CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap f)).comp
      (z.comp (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap g)) (add_zero n))
      (zero_add n)).v p q hpq
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q),
    CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq,
    CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq,
    CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q), assoc]

/-- Degree `0 : ℕ` is the upper boundary of `ComplexShape.embeddingDownNat`. -/
theorem boundaryLE_embeddingDownNat_zero : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
  ComplexShape.embeddingDownNat.boundaryLE (k' := 1) (by simp) (by
    intro i hi
    change -(i : ℤ) = 1 at hi
    omega)

/-- No positive degree `n + 1 : ℕ` lies in the upper boundary of `ComplexShape.embeddingDownNat`. -/
theorem not_boundaryLE_embeddingDownNat_succ (n : ℕ) :
    ¬ ComplexShape.embeddingDownNat.BoundaryLE (n + 1) :=
  ComplexShape.embeddingDownNat.not_boundaryLE_prev (j := n) (by simp)

/-- Characterization of `BoundaryLE` for `ComplexShape.embeddingDownNat`: `0` is the unique
boundary index. -/
theorem boundaryLE_embeddingDownNat_iff (n : ℕ) :
    ComplexShape.embeddingDownNat.BoundaryLE n ↔ n = 0 := by
  cases n with
  | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ boundaryLE_embeddingDownNat_zero⟩
  | succ m =>
    exact ⟨fun h ↦ False.elim (not_boundaryLE_embeddingDownNat_succ m h), fun h ↦ by cases h⟩

/-- Good truncation `T_{C, D}` at degree zero of `homCochainComplex C D`, equal to
`(ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat).obj (homCochainComplex C D)`. -/
abbrev truncatedHomChainComplex (C D : ChainComplex V ℤ) : ChainComplex AddCommGrpCat.{v} ℕ :=
  (homCochainComplex C D).truncLE' ComplexShape.embeddingDownNat

/-- Definitional agreement between `truncatedHomChainComplex` and `truncLE'Functor.obj`. -/
theorem truncatedHomChainComplex_eq_functor (C D : ChainComplex V ℤ) :
    truncatedHomChainComplex C D =
      (ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{v}).obj
        (homCochainComplex C D) := by
  rfl

/-- Precomposition chain map `truncatedHomChainComplex C D ⟶ truncatedHomChainComplex C' D`
induced by `f : C' ⟶ C`. -/
abbrev truncatedHomPrecomp {C' C : ChainComplex V ℤ} (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    truncatedHomChainComplex C D ⟶ truncatedHomChainComplex C' D :=
  HomologicalComplex.truncLE'Map (homCochainPrecomp f D) ComplexShape.embeddingDownNat

/-- Postcomposition chain map `truncatedHomChainComplex C D ⟶ truncatedHomChainComplex C D'`
induced by `g : D ⟶ D'`. -/
abbrev truncatedHomPostcomp (C : ChainComplex V ℤ) {D D' : ChainComplex V ℤ} (g : D ⟶ D') :
    truncatedHomChainComplex C D ⟶ truncatedHomChainComplex C D' :=
  HomologicalComplex.truncLE'Map (homCochainPostcomp C g) ComplexShape.embeddingDownNat

@[simp]
theorem truncatedHomPrecomp_id (C D : ChainComplex V ℤ) :
    truncatedHomPrecomp (𝟙 C) D = 𝟙 (truncatedHomChainComplex C D) := by
  dsimp only [truncatedHomPrecomp, truncatedHomChainComplex]
  rw [homCochainPrecomp_id, HomologicalComplex.truncLE'Map_id]

@[simp]
theorem truncatedHomPrecomp_comp {C'' C' C : ChainComplex V ℤ}
    (f' : C'' ⟶ C') (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    truncatedHomPrecomp (f' ≫ f) D = truncatedHomPrecomp f D ≫ truncatedHomPrecomp f' D := by
  dsimp only [truncatedHomPrecomp]
  rw [homCochainPrecomp_comp, HomologicalComplex.truncLE'Map_comp]

@[simp]
theorem truncatedHomPostcomp_id (C D : ChainComplex V ℤ) :
    truncatedHomPostcomp C (𝟙 D) = 𝟙 (truncatedHomChainComplex C D) := by
  dsimp only [truncatedHomPostcomp, truncatedHomChainComplex]
  rw [homCochainPostcomp_id, HomologicalComplex.truncLE'Map_id]

@[simp]
theorem truncatedHomPostcomp_comp (C : ChainComplex V ℤ) {D D' D'' : ChainComplex V ℤ}
    (g : D ⟶ D') (g' : D' ⟶ D'') :
    truncatedHomPostcomp C (g ≫ g') = truncatedHomPostcomp C g ≫ truncatedHomPostcomp C g' := by
  dsimp only [truncatedHomPostcomp]
  rw [homCochainPostcomp_comp, HomologicalComplex.truncLE'Map_comp]

theorem truncatedHomPrecomp_postcomp {C' C D D' : ChainComplex V ℤ}
    (f : C' ⟶ C) (g : D ⟶ D') :
    truncatedHomPrecomp f D ≫ truncatedHomPostcomp C' g =
      truncatedHomPostcomp C g ≫ truncatedHomPrecomp f D' := by
  dsimp only [truncatedHomPrecomp, truncatedHomPostcomp]
  rw [← HomologicalComplex.truncLE'Map_comp, homCochainPrecomp_postcomp,
    HomologicalComplex.truncLE'Map_comp]

/-- Canonical kernel-fork isomorphism identifying `(homCochainComplex C D).cycles 0` with
`AddCommGrpCat.of (HomComplex.Cocycle (negToCochain C) (negToCochain D) 0)`. -/
def cyclesZeroIsoCocycle (C D : ChainComplex V ℤ) :
    (homCochainComplex C D).cycles 0 ≅
      AddCommGrpCat.of
        (CochainComplex.HomComplex.Cocycle (negToCochain C) (negToCochain D) 0) :=
  IsLimit.conePointUniqueUpToIso
    (HomologicalComplex.cyclesIsKernel (homCochainComplex C D) 0 1
      ((ComplexShape.up ℤ).next_eq' (zero_add 1)))
    (CochainComplex.HomComplex.Cocycle.isKernel (negToCochain C) (negToCochain D) 0
      (m := 1) (zero_add 1))

@[reassoc (attr := simp)]
theorem cyclesZeroIsoCocycle_hom_toCochain (C D : ChainComplex V ℤ) :
    (cyclesZeroIsoCocycle C D).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain D) 0) =
      (homCochainComplex C D).iCycles 0 :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (HomologicalComplex.cyclesIsKernel (homCochainComplex C D) 0 1
      ((ComplexShape.up ℤ).next_eq' (zero_add 1)))
    (CochainComplex.HomComplex.Cocycle.isKernel (negToCochain C) (negToCochain D) 0
      (m := 1) (zero_add 1))
    WalkingParallelPair.zero

@[reassoc (attr := simp)]
theorem cyclesZeroIsoCocycle_inv_iCycles (C D : ChainComplex V ℤ) :
    (cyclesZeroIsoCocycle C D).inv ≫ (homCochainComplex C D).iCycles 0 =
      AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
        (negToCochain C) (negToCochain D) 0) :=
  IsLimit.conePointUniqueUpToIso_inv_comp
    (HomologicalComplex.cyclesIsKernel (homCochainComplex C D) 0 1
      ((ComplexShape.up ℤ).next_eq' (zero_add 1)))
    (CochainComplex.HomComplex.Cocycle.isKernel (negToCochain C) (negToCochain D) 0
      (m := 1) (zero_add 1))
    WalkingParallelPair.zero

/-- Canonical degree-zero isomorphism
`(truncatedHomChainComplex C D).X 0 ≅ AddCommGrpCat.of (Cocycle (negToCochain C) (negToCochain D) 0)`. -/
def truncatedHomZeroIsoCocycle (C D : ChainComplex V ℤ) :
    (truncatedHomChainComplex C D).X 0 ≅
      AddCommGrpCat.of
        (CochainComplex.HomComplex.Cocycle (negToCochain C) (negToCochain D) 0) :=
  ((homCochainComplex C D).truncLE'XIsoCycles ComplexShape.embeddingDownNat
    (i' := 0) (by simp) boundaryLE_embeddingDownNat_zero) ≪≫
    cyclesZeroIsoCocycle C D

/-- Canonical positive-degree isomorphism
`(truncatedHomChainComplex C D).X (n + 1) ≅ (homCochainComplex C D).X (-((n + 1 : ℕ) : ℤ))`. -/
def truncatedHomSuccIsoCochain (C D : ChainComplex V ℤ) (n : ℕ) :
    (truncatedHomChainComplex C D).X (n + 1) ≅
      (homCochainComplex C D).X (-((n + 1 : ℕ) : ℤ)) :=
  (homCochainComplex C D).truncLE'XIso ComplexShape.embeddingDownNat
    (i' := -((n + 1 : ℕ) : ℤ)) (by simp [ComplexShape.embeddingDownNat])
    (not_boundaryLE_embeddingDownNat_succ n)

/-- The degree-`1 → 0` differential of `truncatedHomChainComplex C D`, followed by the cocycle
inclusion into degree-zero cochains, coincides with `(homCochainComplex C D).d (-1) 0`. -/
theorem truncatedHom_d_one_zero_toCochain (C D : ChainComplex V ℤ) :
    (truncatedHomSuccIsoCochain C D 0).inv ≫
        (truncatedHomChainComplex C D).d 1 0 ≫
        (truncatedHomZeroIsoCocycle C D).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain D) 0) =
      (homCochainComplex C D).d (-1) 0 := by
  dsimp only [truncatedHomChainComplex, truncatedHomSuccIsoCochain, truncatedHomZeroIsoCocycle,
    Iso.trans_hom]
  rw [HomologicalComplex.truncLE'_d_eq_toCycles (homCochainComplex C D)
      ComplexShape.embeddingDownNat (show (ComplexShape.down ℕ).Rel 1 0 by simp)
      (i' := (-1 : ℤ)) (j' := 0) (by simp [ComplexShape.embeddingDownNat])
      (by simp) boundaryLE_embeddingDownNat_zero]
  simp only [assoc, Iso.inv_hom_id_assoc, cyclesZeroIsoCocycle_hom_toCochain,
    HomologicalComplex.toCycles_i]

/-- Higher differentials `(n + 2) → (n + 1)` of `truncatedHomChainComplex C D` match the original
differentials of `homCochainComplex C D`. -/
theorem truncatedHom_d_succ_succ (C D : ChainComplex V ℤ) (n : ℕ) :
    (truncatedHomSuccIsoCochain C D (n + 1)).inv ≫
        (truncatedHomChainComplex C D).d (n + 2) (n + 1) ≫
        (truncatedHomSuccIsoCochain C D n).hom =
      (homCochainComplex C D).d (-((n + 2 : ℕ) : ℤ)) (-((n + 1 : ℕ) : ℤ)) := by
  dsimp only [truncatedHomChainComplex, truncatedHomSuccIsoCochain]
  rw [HomologicalComplex.truncLE'_d_eq (homCochainComplex C D)
      ComplexShape.embeddingDownNat (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) by simp)
      (i' := -((n + 2 : ℕ) : ℤ)) (j' := -((n + 1 : ℕ) : ℤ))
      (by simp [ComplexShape.embeddingDownNat]) (by simp [ComplexShape.embeddingDownNat])
      (not_boundaryLE_embeddingDownNat_succ n)]
  simp only [assoc, Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc]

end TruncatedHomComplex

/-! ### Section 4: Simplicial abelian mapping group `A_{C, D} = Γ(T_{C, D})` and Kan complex -/

section SimplicialMappingObject

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- The simplicial abelian mapping group `A_{C, D} = Γ(T_{C, D})` obtained by applying the
Dold–Kan inverse functor `CategoryTheory.Abelian.DoldKan.Γ` on `AddCommGrpCat` to
`truncatedHomChainComplex C D`. -/
abbrev mappingSimplicialAbelianGroup (C D : ChainComplex V ℤ) :
    SimplicialObject AddCommGrpCat.{v} :=
  CategoryTheory.Abelian.DoldKan.Γ.obj (truncatedHomChainComplex C D)

/-- Precomposition morphism `A_{C, D} ⟶ A_{C', D}` of simplicial abelian mapping groups induced by
a chain map `f : C' ⟶ C`. -/
def mappingSimplicialPrecomp {C' C : ChainComplex V ℤ} (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    mappingSimplicialAbelianGroup C D ⟶ mappingSimplicialAbelianGroup C' D :=
  CategoryTheory.Abelian.DoldKan.Γ.map (truncatedHomPrecomp f D)

/-- Postcomposition morphism `A_{C, D} ⟶ A_{C, D'}` of simplicial abelian mapping groups induced by
a chain map `g : D ⟶ D'`. -/
def mappingSimplicialPostcomp (C : ChainComplex V ℤ) {D D' : ChainComplex V ℤ} (g : D ⟶ D') :
    mappingSimplicialAbelianGroup C D ⟶ mappingSimplicialAbelianGroup C D' :=
  CategoryTheory.Abelian.DoldKan.Γ.map (truncatedHomPostcomp C g)

@[simp]
theorem mappingSimplicialPrecomp_id (C D : ChainComplex V ℤ) :
    mappingSimplicialPrecomp (𝟙 C) D = 𝟙 (mappingSimplicialAbelianGroup C D) := by
  dsimp only [mappingSimplicialPrecomp, mappingSimplicialAbelianGroup]
  rw [truncatedHomPrecomp_id, CategoryTheory.Functor.map_id]

@[simp]
theorem mappingSimplicialPrecomp_comp {C'' C' C : ChainComplex V ℤ}
    (f' : C'' ⟶ C') (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    mappingSimplicialPrecomp (f' ≫ f) D =
      mappingSimplicialPrecomp f D ≫ mappingSimplicialPrecomp f' D := by
  dsimp only [mappingSimplicialPrecomp, mappingSimplicialAbelianGroup]
  rw [truncatedHomPrecomp_comp, CategoryTheory.Functor.map_comp]

@[simp]
theorem mappingSimplicialPostcomp_id (C D : ChainComplex V ℤ) :
    mappingSimplicialPostcomp C (𝟙 D) = 𝟙 (mappingSimplicialAbelianGroup C D) := by
  dsimp only [mappingSimplicialPostcomp, mappingSimplicialAbelianGroup]
  rw [truncatedHomPostcomp_id, CategoryTheory.Functor.map_id]

@[simp]
theorem mappingSimplicialPostcomp_comp (C : ChainComplex V ℤ) {D D' D'' : ChainComplex V ℤ}
    (g : D ⟶ D') (g' : D' ⟶ D'') :
    mappingSimplicialPostcomp C (g ≫ g') =
      mappingSimplicialPostcomp C g ≫ mappingSimplicialPostcomp C g' := by
  dsimp only [mappingSimplicialPostcomp, mappingSimplicialAbelianGroup]
  rw [truncatedHomPostcomp_comp, CategoryTheory.Functor.map_comp]

theorem mappingSimplicialPrecomp_postcomp {C' C D D' : ChainComplex V ℤ}
    (f : C' ⟶ C) (g : D ⟶ D') :
    mappingSimplicialPrecomp f D ≫ mappingSimplicialPostcomp C' g =
      mappingSimplicialPostcomp C g ≫ mappingSimplicialPrecomp f D' := by
  dsimp only [mappingSimplicialPrecomp, mappingSimplicialPostcomp, mappingSimplicialAbelianGroup]
  rw [← CategoryTheory.Functor.map_comp, truncatedHomPrecomp_postcomp,
    CategoryTheory.Functor.map_comp]

/-- Bifunctor `(ChainComplex V ℤ)ᵒᵖ ⥤ ChainComplex V ℤ ⥤ SimplicialObject AddCommGrpCat`
assembling `mappingSimplicialAbelianGroup`, `mappingSimplicialPrecomp`, and
`mappingSimplicialPostcomp`. -/
def mappingSimplicialBifunctor :
    (ChainComplex V ℤ)ᵒᵖ ⥤ ChainComplex V ℤ ⥤ SimplicialObject AddCommGrpCat.{v} where
  obj C :=
    { obj := fun D ↦ mappingSimplicialAbelianGroup C.unop D
      map := fun g ↦ mappingSimplicialPostcomp C.unop g
      map_id := fun D ↦ mappingSimplicialPostcomp_id C.unop D
      map_comp := fun g g' ↦ mappingSimplicialPostcomp_comp C.unop g g' }
  map f :=
    { app := fun D ↦ mappingSimplicialPrecomp f.unop D
      naturality := fun _ _ g ↦ (mappingSimplicialPrecomp_postcomp f.unop g).symm }
  map_id C := by
    ext D : 2
    exact mappingSimplicialPrecomp_id C.unop D
  map_comp f f' := by
    ext D : 2
    exact mappingSimplicialPrecomp_comp f'.unop f.unop D

/-- Underlying simplicial set of `mappingSimplicialAbelianGroup C D`. -/
def mappingSimplicialSet (C D : ChainComplex V ℤ) : SSet.{v} :=
  mappingSimplicialAbelianGroup C D ⋙ forget AddCommGrpCat.{v}

/-- Precomposition simplicial map `mappingSimplicialSet C D ⟶ mappingSimplicialSet C' D`. -/
def mappingSimplicialSetPrecomp {C' C : ChainComplex V ℤ} (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    mappingSimplicialSet C D ⟶ mappingSimplicialSet C' D :=
  Functor.whiskerRight (mappingSimplicialPrecomp f D) (forget AddCommGrpCat.{v})

/-- Postcomposition simplicial map `mappingSimplicialSet C D ⟶ mappingSimplicialSet C D'`. -/
def mappingSimplicialSetPostcomp (C : ChainComplex V ℤ) {D D' : ChainComplex V ℤ} (g : D ⟶ D') :
    mappingSimplicialSet C D ⟶ mappingSimplicialSet C D' :=
  Functor.whiskerRight (mappingSimplicialPostcomp C g) (forget AddCommGrpCat.{v})

/-- Degreewise `AddCommGroup` structure on the simplices of `mappingSimplicialSet C D` (activated
locally via `letI` without registering a global `SSet` instance). -/
@[instance_reducible]
def addCommGroupMappingSimplicialSetObj (C D : ChainComplex V ℤ) (n : SimplexCategoryᵒᵖ) :
    AddCommGroup ((mappingSimplicialSet C D).obj n) :=
  inferInstanceAs (AddCommGroup ((mappingSimplicialAbelianGroup C D).obj n))

/-- The underlying simplicial set `mappingSimplicialSet C D` is a Kan complex, proved via the
mounted simplicial-group horn filler `SSet.kanComplex_of_map_add`. -/
theorem kanComplex_mappingSimplicialSet (C D : ChainComplex V ℤ) :
    (mappingSimplicialSet C D).KanComplex := by
  let : ∀ n : SimplexCategoryᵒᵖ, AddGroup ((mappingSimplicialSet C D).obj n) :=
    fun n ↦ (addCommGroupMappingSimplicialSetObj C D n).toAddGroup
  refine SSet.kanComplex_of_map_add (fun {m n} f a b ↦ ?_)
  exact ((mappingSimplicialAbelianGroup C D).map f).hom.map_add a b

/-- The Dold–Kan counit isomorphism `N(A_{C, D}) ≅ T_{C, D}` on `AddCommGrpCat`. -/
def doldKanCounitIso (C D : ChainComplex V ℤ) :
    CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D) ≅
      truncatedHomChainComplex C D :=
  CategoryTheory.Abelian.DoldKan.equivalence.counitIso.app (truncatedHomChainComplex C D)

end SimplicialMappingObject

/-! ### Section 5: Degree-zero Moore subobject, vertex additive equivalence, and naturality -/

section VertexEquivalence

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- Canonical inclusion `(N X)_0 ⟶ X_0` of the degree-zero Moore subobject (`objX X 0 = ⊤`) into
the degree-zero vertex group of `X : SimplicialObject AddCommGrpCat`. -/
def mooreZeroInclusion (X : SimplicialObject AddCommGrpCat.{v}) :
    (CategoryTheory.Abelian.DoldKan.N.obj X).X 0 ⟶ X.obj (op ⦋0⦌) :=
  (AlgebraicTopology.NormalizedMooreComplex.objX X 0).arrow

/-- Because `NormalizedMooreComplex.objX X 0 = ⊤`, `mooreZeroInclusion X` is an isomorphism. -/
theorem isIso_mooreZeroInclusion (X : SimplicialObject AddCommGrpCat.{v}) :
    IsIso (mooreZeroInclusion X) := by
  dsimp only [mooreZeroInclusion, AlgebraicTopology.NormalizedMooreComplex.objX]
  exact Subobject.isIso_top_arrow

/-- Canonical isomorphism `(N X)_0 ≅ X_0` whose forward map is `mooreZeroInclusion X`. -/
def mooreZeroIso (X : SimplicialObject AddCommGrpCat.{v}) :
    (CategoryTheory.Abelian.DoldKan.N.obj X).X 0 ≅ X.obj (op ⦋0⦌) :=
  haveI := isIso_mooreZeroInclusion X
  asIso (mooreZeroInclusion X)

@[simp]
theorem mooreZeroIso_hom (X : SimplicialObject AddCommGrpCat.{v}) :
    (mooreZeroIso X).hom = mooreZeroInclusion X := by
  rfl

@[reassoc (attr := simp)]
theorem mooreZeroInclusion_naturality {X Y : SimplicialObject AddCommGrpCat.{v}} (α : X ⟶ Y) :
    (CategoryTheory.Abelian.DoldKan.N.map α).f 0 ≫ mooreZeroInclusion Y =
      mooreZeroInclusion X ≫ α.app (op ⦋0⦌) :=
  Subobject.factorThru_arrow _ _ (Subobject.top_factors _)

@[reassoc]
theorem app_zero_mooreZeroIso_inv {X Y : SimplicialObject AddCommGrpCat.{v}} (α : X ⟶ Y) :
    α.app (op ⦋0⦌) ≫ (mooreZeroIso Y).inv =
      (mooreZeroIso X).inv ≫ (CategoryTheory.Abelian.DoldKan.N.map α).f 0 := by
  rw [← cancel_mono (mooreZeroIso Y).hom, assoc, Iso.inv_hom_id, comp_id, assoc,
    mooreZeroIso_hom, mooreZeroInclusion_naturality, ← mooreZeroIso_hom, Iso.inv_hom_id_assoc]

/-- Degree-zero `AddCommGrpCat` isomorphism between `A_{C, D}_0` and `0`-cocycles of
`HomComplex (negToCochain C) (negToCochain D)`, via `(mooreZeroIso _).symm`, the Dold–Kan counit
at degree `0`, `truncLE'XIsoCycles`, and `cyclesZeroIsoCocycle`. -/
def vertexIsoCocycle (C D : ChainComplex V ℤ) :
    (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌) ≅
      AddCommGrpCat.of
        (CochainComplex.HomComplex.Cocycle (negToCochain C) (negToCochain D) 0) :=
  (mooreZeroIso (mappingSimplicialAbelianGroup C D)).symm ≪≫
    (HomologicalComplex.eval AddCommGrpCat.{v} (ComplexShape.down ℕ) 0).mapIso
      (doldKanCounitIso C D) ≪≫
    truncatedHomZeroIsoCocycle C D

/-- Additive equivalence underlying an isomorphism in `AddCommGrpCat`. -/
def addEquivOfAddCommGrpIso {A B : AddCommGrpCat.{v}} (e : A ≅ B) :
    (A : Type v) ≃+ (B : Type v) where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y
  map_add' := e.hom.hom.map_add

/-- Exact degree-zero additive equivalence `A_{C, D}_0 ≃+ (C ⟶ D)` constructed from
`mooreZeroInclusion`, the Dold–Kan counit `N(Γ(T)) ≅ T`, `truncLE'XIsoCycles`,
`cyclesZeroIsoCocycle`, `Cocycle.equivHom`, and `negToCochainHomAddEquiv`. -/
def vertexAddEquivHom (C D : ChainComplex V ℤ) :
    ((mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌) : Type v) ≃+ (C ⟶ D) :=
  (addEquivOfAddCommGrpIso (vertexIsoCocycle C D)).trans
    ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C) (negToCochain D)).symm.trans
      (negToCochainHomAddEquiv C D).symm)

/-- Degree-zero Moore subobject additive equivalence `(N A_{C, D})_0 ≃+ (C ⟶ D)` compatible with
`mooreZeroInclusion` and `vertexAddEquivHom`. -/
def mooreZeroAddEquivHom (C D : ChainComplex V ℤ) :
    (((CategoryTheory.Abelian.DoldKan.N.obj
      (mappingSimplicialAbelianGroup C D)).X 0 : AddCommGrpCat.{v}) : Type v) ≃+ (C ⟶ D) :=
  (addEquivOfAddCommGrpIso (mooreZeroIso (mappingSimplicialAbelianGroup C D))).trans
    (vertexAddEquivHom C D)

@[simp]
theorem vertexAddEquivHom_mooreZeroInclusion (C D : ChainComplex V ℤ)
    (x : (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).X 0) :
    vertexAddEquivHom C D ((mooreZeroInclusion (mappingSimplicialAbelianGroup C D)).hom x) =
      mooreZeroAddEquivHom C D x := by
  rfl

/-- Explicit additive homomorphism `A_{C, D}_0 →+ (C ⟶ D)`. -/
def vertexToHom (C D : ChainComplex V ℤ) :
    ((mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌) : Type v) →+ (C ⟶ D) :=
  (vertexAddEquivHom C D).toAddMonoidHom

/-- Explicit additive homomorphism `(C ⟶ D) →+ A_{C, D}_0`. -/
def homToVertex (C D : ChainComplex V ℤ) :
    (C ⟶ D) →+ ((mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌) : Type v) :=
  (vertexAddEquivHom C D).symm.toAddMonoidHom

theorem vertexIsoCocycle_hom_toCochain (C D : ChainComplex V ℤ)
    (v : (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌)) :
    ((vertexIsoCocycle C D).hom.hom v :
      CochainComplex.HomComplex.Cochain (negToCochain C) (negToCochain D) 0) =
      CochainComplex.HomComplex.Cochain.ofHom
        (negToCochainMap (vertexAddEquivHom C D v)) := by
  dsimp only [vertexAddEquivHom, AddEquiv.trans_apply, addEquivOfAddCommGrpIso]
  change ((vertexIsoCocycle C D).hom.hom v : CochainComplex.HomComplex.Cochain _ _ 0) =
    CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (cochainHomToChain
      (CochainComplex.HomComplex.Cocycle.homOf ((vertexIsoCocycle C D).hom.hom v))))
  rw [negToCochainMap_cochainHomToChain,
    CochainComplex.HomComplex.Cocycle.cochain_ofHom_homOf_eq_coe]

private theorem vertexIsoCocycle_precomp_comm {C' C : ChainComplex V ℤ}
    (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    (mappingSimplicialPrecomp f D).app (op ⦋0⦌) ≫
        (vertexIsoCocycle C' D).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C') (negToCochain D) 0) =
      (vertexIsoCocycle C D).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain D) 0) ≫
        (homCochainPrecomp f D).f 0 := by
  dsimp only [vertexIsoCocycle, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    HomologicalComplex.eval_map, truncatedHomZeroIsoCocycle]
  simp only [assoc, cyclesZeroIsoCocycle_hom_toCochain, cyclesZeroIsoCocycle_hom_toCochain_assoc]
  rw [app_zero_mooreZeroIso_inv_assoc]
  have hCounit0 :
      (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPrecomp f D)).f 0 ≫
        (doldKanCounitIso C' D).hom.f 0 =
      (doldKanCounitIso C D).hom.f 0 ≫ (truncatedHomPrecomp f D).f 0 :=
    HomologicalComplex.congr_hom
      (CategoryTheory.Abelian.DoldKan.equivalence.counit.naturality (truncatedHomPrecomp f D)) 0
  rw [reassoc_of% hCounit0]
  have hTrunc :
      (truncatedHomPrecomp f D).f 0 ≫
        ((homCochainComplex C' D).truncLE'XIsoCycles ComplexShape.embeddingDownNat
          (i' := 0) (by simp) boundaryLE_embeddingDownNat_zero).hom =
      ((homCochainComplex C D).truncLE'XIsoCycles ComplexShape.embeddingDownNat
        (i' := 0) (by simp) boundaryLE_embeddingDownNat_zero).hom ≫
        HomologicalComplex.cyclesMap (homCochainPrecomp f D) 0 := by
    dsimp only [truncatedHomPrecomp]
    rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap (homCochainPrecomp f D)
      ComplexShape.embeddingDownNat boundaryLE_embeddingDownNat_zero (i' := 0) (by simp)]
    simp only [assoc, Iso.inv_hom_id, comp_id]
  rw [reassoc_of% hTrunc, HomologicalComplex.cyclesMap_i]

private theorem vertexIsoCocycle_postcomp_comm (C : ChainComplex V ℤ)
    {D D' : ChainComplex V ℤ} (g : D ⟶ D') :
    (mappingSimplicialPostcomp C g).app (op ⦋0⦌) ≫
        (vertexIsoCocycle C D').hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain D') 0) =
      (vertexIsoCocycle C D).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain D) 0) ≫
        (homCochainPostcomp C g).f 0 := by
  dsimp only [vertexIsoCocycle, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    HomologicalComplex.eval_map, truncatedHomZeroIsoCocycle]
  simp only [assoc, cyclesZeroIsoCocycle_hom_toCochain, cyclesZeroIsoCocycle_hom_toCochain_assoc]
  rw [app_zero_mooreZeroIso_inv_assoc]
  have hCounit :
      (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPostcomp C g)).f 0 ≫
        (doldKanCounitIso C D').hom.f 0 =
      (doldKanCounitIso C D).hom.f 0 ≫ (truncatedHomPostcomp C g).f 0 :=
    HomologicalComplex.congr_hom
      (CategoryTheory.Abelian.DoldKan.equivalence.counit.naturality (truncatedHomPostcomp C g)) 0
  rw [reassoc_of% hCounit]
  have hTrunc :
      (truncatedHomPostcomp C g).f 0 ≫
        ((homCochainComplex C D').truncLE'XIsoCycles ComplexShape.embeddingDownNat
          (i' := 0) (by simp) boundaryLE_embeddingDownNat_zero).hom =
      ((homCochainComplex C D).truncLE'XIsoCycles ComplexShape.embeddingDownNat
        (i' := 0) (by simp) boundaryLE_embeddingDownNat_zero).hom ≫
        HomologicalComplex.cyclesMap (homCochainPostcomp C g) 0 := by
    dsimp only [truncatedHomPostcomp]
    rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap (homCochainPostcomp C g)
      ComplexShape.embeddingDownNat boundaryLE_embeddingDownNat_zero (i' := 0) (by simp)]
    simp only [assoc, Iso.inv_hom_id, comp_id]
  rw [reassoc_of% hTrunc, HomologicalComplex.cyclesMap_i]

/-- Naturality of `vertexAddEquivHom` under precomposition by an original chain map `f : C' ⟶ C`. -/
theorem vertexAddEquivHom_precomp {C' C : ChainComplex V ℤ} (f : C' ⟶ C)
    (D : ChainComplex V ℤ) (v : (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌)) :
    vertexAddEquivHom C' D (((mappingSimplicialPrecomp f D).app (op ⦋0⦌)).hom v) =
      f ≫ vertexAddEquivHom C D v := by
  apply (negToCochainHomAddEquiv C' D).injective
  apply (CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain D)).injective
  apply CochainComplex.HomComplex.Cocycle.ext
  change CochainComplex.HomComplex.Cochain.ofHom
      (negToCochainMap (vertexAddEquivHom C' D
        (((mappingSimplicialPrecomp f D).app (op ⦋0⦌)).hom v))) =
    CochainComplex.HomComplex.Cochain.ofHom
      (negToCochainMap (f ≫ vertexAddEquivHom C D v))
  rw [← vertexIsoCocycle_hom_toCochain]
  have hComm := ConcreteCategory.congr_hom (vertexIsoCocycle_precomp_comm f D) v
  change ((vertexIsoCocycle C' D).hom.hom
      (((mappingSimplicialPrecomp f D).app (op ⦋0⦌)).hom v) :
      CochainComplex.HomComplex.Cochain _ _ 0) =
    ((homCochainPrecomp f D).f 0).hom ((vertexIsoCocycle C D).hom.hom v :
      CochainComplex.HomComplex.Cochain _ _ 0) at hComm
  rw [hComm, vertexIsoCocycle_hom_toCochain, negToCochainMap_comp,
    CochainComplex.HomComplex.Cochain.ofHom_comp]
  rfl

/-- Naturality of `(vertexAddEquivHom _ _).symm` under precomposition by `f : C' ⟶ C`. -/
theorem vertexAddEquivHom_symm_precomp {C' C : ChainComplex V ℤ} (f : C' ⟶ C)
    (D : ChainComplex V ℤ) (u : C ⟶ D) :
    ((mappingSimplicialPrecomp f D).app (op ⦋0⦌)).hom ((vertexAddEquivHom C D).symm u) =
      (vertexAddEquivHom C' D).symm (f ≫ u) := by
  apply (vertexAddEquivHom C' D).injective
  rw [vertexAddEquivHom_precomp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Naturality of `vertexAddEquivHom` under postcomposition by an original chain map `g : D ⟶ D'`. -/
theorem vertexAddEquivHom_postcomp (C : ChainComplex V ℤ) {D D' : ChainComplex V ℤ}
    (g : D ⟶ D') (v : (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌)) :
    vertexAddEquivHom C D' (((mappingSimplicialPostcomp C g).app (op ⦋0⦌)).hom v) =
      vertexAddEquivHom C D v ≫ g := by
  apply (negToCochainHomAddEquiv C D').injective
  apply (CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C) (negToCochain D')).injective
  apply CochainComplex.HomComplex.Cocycle.ext
  change CochainComplex.HomComplex.Cochain.ofHom
      (negToCochainMap (vertexAddEquivHom C D'
        (((mappingSimplicialPostcomp C g).app (op ⦋0⦌)).hom v))) =
    CochainComplex.HomComplex.Cochain.ofHom
      (negToCochainMap (vertexAddEquivHom C D v ≫ g))
  rw [← vertexIsoCocycle_hom_toCochain]
  have hComm := ConcreteCategory.congr_hom (vertexIsoCocycle_postcomp_comm C g) v
  change ((vertexIsoCocycle C D').hom.hom
      (((mappingSimplicialPostcomp C g).app (op ⦋0⦌)).hom v) :
      CochainComplex.HomComplex.Cochain _ _ 0) =
    ((homCochainPostcomp C g).f 0).hom ((vertexIsoCocycle C D).hom.hom v :
      CochainComplex.HomComplex.Cochain _ _ 0) at hComm
  rw [hComm, vertexIsoCocycle_hom_toCochain, negToCochainMap_comp,
    CochainComplex.HomComplex.Cochain.ofHom_comp]
  rfl

/-- Naturality of `(vertexAddEquivHom _ _).symm` under postcomposition by `g : D ⟶ D'`. -/
theorem vertexAddEquivHom_symm_postcomp (C : ChainComplex V ℤ) {D D' : ChainComplex V ℤ}
    (g : D ⟶ D') (u : C ⟶ D) :
    ((mappingSimplicialPostcomp C g).app (op ⦋0⦌)).hom ((vertexAddEquivHom C D).symm u) =
      (vertexAddEquivHom C D').symm (u ≫ g) := by
  apply (vertexAddEquivHom C D').injective
  rw [vertexAddEquivHom_postcomp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end VertexEquivalence

/-! ### Section 6: Normalized Moore differential `N_1 → N_0 ↪ A_0` and nullhomotopic chain maps -/

section MooreBoundaries

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- The original normalized Moore differential from degree `1` to degree `0`, composed with the
canonical degree-zero Moore subobject inclusion `(N A_{C, D})_0 ⟶ A_{C, D}_0`. -/
def mooreBoundaryToVertices (C D : ChainComplex V ℤ) :
    (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).X 1 ⟶
      (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌) :=
  (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).d 1 0 ≫
    mooreZeroInclusion (mappingSimplicialAbelianGroup C D)

/-- Identification of `mooreBoundaryToVertices` with `NormalizedMooreComplex.objD _ 0 ≫ arrow`. -/
theorem mooreBoundaryToVertices_eq_objD (C D : ChainComplex V ℤ) :
    mooreBoundaryToVertices C D =
      AlgebraicTopology.NormalizedMooreComplex.objD (mappingSimplicialAbelianGroup C D) 0 ≫
        (AlgebraicTopology.NormalizedMooreComplex.objX
          (mappingSimplicialAbelianGroup C D) 0).arrow := by
  dsimp only [mooreBoundaryToVertices, mooreZeroInclusion, CategoryTheory.Abelian.DoldKan.N]
  rw [AlgebraicTopology.normalizedMooreComplex_objD]

/-- Identification of `mooreBoundaryToVertices` with the degree-`1` Moore subobject arrow followed
by the simplicial face map `δ 0`. -/
theorem mooreBoundaryToVertices_eq_δ₀ (C D : ChainComplex V ℤ) :
    mooreBoundaryToVertices C D =
      (AlgebraicTopology.NormalizedMooreComplex.objX
          (mappingSimplicialAbelianGroup C D) 1).arrow ≫
        (mappingSimplicialAbelianGroup C D).δ (0 : Fin 2) := by
  rw [mooreBoundaryToVertices_eq_objD]
  dsimp only [AlgebraicTopology.NormalizedMooreComplex.objD,
    AlgebraicTopology.NormalizedMooreComplex.objX]
  have : IsIso (⊤ : Subobject ((mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌))).arrow :=
    Subobject.isIso_top_arrow
  rw [assoc, assoc, IsIso.inv_hom_id, comp_id]

/-- Naturality of `mooreBoundaryToVertices` under precomposition by `f : C' ⟶ C`. -/
@[reassoc]
theorem mooreBoundaryToVertices_precomp {C' C : ChainComplex V ℤ}
    (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPrecomp f D)).f 1 ≫
        mooreBoundaryToVertices C' D =
      mooreBoundaryToVertices C D ≫ (mappingSimplicialPrecomp f D).app (op ⦋0⦌) := by
  dsimp only [mooreBoundaryToVertices]
  rw [← assoc, (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPrecomp f D)).comm 1 0,
    assoc, mooreZeroInclusion_naturality, assoc]

/-- Naturality of `mooreBoundaryToVertices` under postcomposition by `g : D ⟶ D'`. -/
@[reassoc]
theorem mooreBoundaryToVertices_postcomp (C : ChainComplex V ℤ)
    {D D' : ChainComplex V ℤ} (g : D ⟶ D') :
    (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPostcomp C g)).f 1 ≫
        mooreBoundaryToVertices C D' =
      mooreBoundaryToVertices C D ≫ (mappingSimplicialPostcomp C g).app (op ⦋0⦌) := by
  dsimp only [mooreBoundaryToVertices]
  rw [← assoc, (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPostcomp C g)).comm 1 0,
    assoc, mooreZeroInclusion_naturality, assoc]

/-- Canonical `AddCommGrpCat` isomorphism identifying `(N A_{C, D})_1` with degree-`(-1)` cochains
`Cochain (negToCochain C) (negToCochain D) (-1)` via the Dold–Kan counit and `truncLE'XIso`. -/
def mooreOneIsoCochainNegOne (C D : ChainComplex V ℤ) :
    (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).X 1 ≅
      (homCochainComplex C D).X (-1) :=
  (HomologicalComplex.eval AddCommGrpCat.{v} (ComplexShape.down ℕ) 1).mapIso
      (doldKanCounitIso C D) ≪≫
    truncatedHomSuccIsoCochain C D 0

/-- Naturality of `mooreOneIsoCochainNegOne` under precomposition by `f : C' ⟶ C`. -/
theorem mooreOneIsoCochainNegOne_precomp {C' C : ChainComplex V ℤ}
    (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPrecomp f D)).f 1 ≫
        (mooreOneIsoCochainNegOne C' D).hom =
      (mooreOneIsoCochainNegOne C D).hom ≫ (homCochainPrecomp f D).f (-1) := by
  dsimp only [mooreOneIsoCochainNegOne, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.eval_map, truncatedHomSuccIsoCochain]
  have hCounit :
      (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPrecomp f D)).f 1 ≫
        (doldKanCounitIso C' D).hom.f 1 =
      (doldKanCounitIso C D).hom.f 1 ≫ (truncatedHomPrecomp f D).f 1 :=
    HomologicalComplex.congr_hom
      (CategoryTheory.Abelian.DoldKan.equivalence.counit.naturality (truncatedHomPrecomp f D)) 1
  rw [reassoc_of% hCounit]
  dsimp only [truncatedHomPrecomp]
  rw [HomologicalComplex.truncLE'Map_f_eq (homCochainPrecomp f D)
    ComplexShape.embeddingDownNat (not_boundaryLE_embeddingDownNat_succ 0) (i' := -1)
    (by simp [ComplexShape.embeddingDownNat])]
  simp only [assoc, Iso.inv_hom_id, comp_id]

/-- Naturality of `mooreOneIsoCochainNegOne` under postcomposition by `g : D ⟶ D'`. -/
theorem mooreOneIsoCochainNegOne_postcomp (C : ChainComplex V ℤ)
    {D D' : ChainComplex V ℤ} (g : D ⟶ D') :
    (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPostcomp C g)).f 1 ≫
        (mooreOneIsoCochainNegOne C D').hom =
      (mooreOneIsoCochainNegOne C D).hom ≫ (homCochainPostcomp C g).f (-1) := by
  dsimp only [mooreOneIsoCochainNegOne, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.eval_map, truncatedHomSuccIsoCochain]
  have hCounit :
      (CategoryTheory.Abelian.DoldKan.N.map (mappingSimplicialPostcomp C g)).f 1 ≫
        (doldKanCounitIso C D').hom.f 1 =
      (doldKanCounitIso C D).hom.f 1 ≫ (truncatedHomPostcomp C g).f 1 :=
    HomologicalComplex.congr_hom
      (CategoryTheory.Abelian.DoldKan.equivalence.counit.naturality (truncatedHomPostcomp C g)) 1
  rw [reassoc_of% hCounit]
  dsimp only [truncatedHomPostcomp]
  rw [HomologicalComplex.truncLE'Map_f_eq (homCochainPostcomp C g)
    ComplexShape.embeddingDownNat (not_boundaryLE_embeddingDownNat_succ 0) (i' := -1)
    (by simp [ComplexShape.embeddingDownNat])]
  simp only [assoc, Iso.inv_hom_id, comp_id]

/-- Exact transport of the normalized Moore differential `(N A_{C, D})_1 → (N A_{C, D})_0 ↪ A_0`
across the Dold–Kan counit naturality square to `HomComplex.δ (-1) 0`. -/
theorem mooreBoundaryToVertices_comp_toCochain (C D : ChainComplex V ℤ) :
    mooreBoundaryToVertices C D ≫
        (vertexIsoCocycle C D).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain D) 0) =
      (mooreOneIsoCochainNegOne C D).hom ≫ (homCochainComplex C D).d (-1) 0 := by
  dsimp only [mooreBoundaryToVertices, vertexIsoCocycle, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, HomologicalComplex.eval_map, mooreOneIsoCochainNegOne]
  have hCancel :
      mooreZeroInclusion (mappingSimplicialAbelianGroup C D) ≫
        (mooreZeroIso (mappingSimplicialAbelianGroup C D)).inv = 𝟙 _ :=
    (mooreZeroIso (mappingSimplicialAbelianGroup C D)).hom_inv_id
  simp only [assoc]
  rw [reassoc_of% hCancel]
  have hCounit :
      (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).d 1 0 ≫
        (doldKanCounitIso C D).hom.f 0 =
      (doldKanCounitIso C D).hom.f 1 ≫
        (truncatedHomChainComplex C D).d 1 0 :=
    ((CategoryTheory.Abelian.DoldKan.equivalence.counit.app
      (truncatedHomChainComplex C D)).comm 1 0).symm
  rw [reassoc_of% hCounit]
  have hTrunc := truncatedHom_d_one_zero_toCochain C D
  have hTrunc' :
      (truncatedHomChainComplex C D).d 1 0 ≫
        (truncatedHomZeroIsoCocycle C D).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain D) 0) =
      (truncatedHomSuccIsoCochain C D 0).hom ≫ (homCochainComplex C D).d (-1) 0 := by
    rw [← cancel_epi (truncatedHomSuccIsoCochain C D 0).inv, hTrunc, Iso.inv_hom_id_assoc]
  rw [hTrunc']

/-- Under `vertexAddEquivHom`, every Moore boundary `(mooreBoundaryToVertices C D) w` maps to the
chain morphism whose corresponding `0`-cochain is `HomComplex.δ (-1) 0` of `w`. -/
theorem vertexAddEquivHom_mooreBoundaryToVertices (C D : ChainComplex V ℤ)
    (w : (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).X 1) :
    CochainComplex.HomComplex.Cochain.ofHom
        (negToCochainMap (vertexAddEquivHom C D ((mooreBoundaryToVertices C D).hom w))) =
      CochainComplex.HomComplex.δ (-1) 0 ((mooreOneIsoCochainNegOne C D).hom.hom w) := by
  rw [← vertexIsoCocycle_hom_toCochain]
  exact ConcreteCategory.congr_hom (mooreBoundaryToVertices_comp_toCochain C D) w

/-- The subgroup of nullhomotopic chain maps `{ f : C ⟶ D | Nonempty (Homotopy f 0) }`. -/
def nullHomotopicSubgroup (C D : ChainComplex V ℤ) : AddSubgroup (C ⟶ D) where
  carrier := { f : C ⟶ D | Nonempty (Homotopy f 0) }
  zero_mem' := ⟨Homotopy.refl 0⟩
  add_mem' := by
    rintro f g ⟨hf⟩ ⟨hg⟩
    exact ⟨by simpa only [add_zero] using hf.add hg⟩
  neg_mem' := by
    rintro f ⟨hf⟩
    refine ⟨{
      hom := fun i j ↦ -hf.hom i j
      zero := fun i j hij ↦ by simp [hf.zero i j hij]
      comm := fun i ↦ by
        have hc := congrArg Neg.neg (hf.comm i)
        have hd : dNext i (fun i j ↦ -hf.hom i j) = -dNext i hf.hom :=
          (dNext i).map_neg hf.hom
        have hp : prevD i (fun i j ↦ -hf.hom i j) = -prevD i hf.hom :=
          (prevD i).map_neg hf.hom
        change (-f).f i = _
        rw [HomologicalComplex.neg_f_apply, hc, hd, hp]
        simp only [HomologicalComplex.zero_f_apply, add_zero]
        abel }⟩

@[simp]
theorem mem_nullHomotopicSubgroup_iff {C D : ChainComplex V ℤ} (f : C ⟶ D) :
    f ∈ nullHomotopicSubgroup C D ↔ Nonempty (Homotopy f 0) :=
  Iff.rfl

/-- Explicit Moore `1`-chain witness associated to a chain homotopy `h : Homotopy f₁ f₂`, defined
via `Cochain.ofHomotopy (negToCochainHomotopy h)`. -/
def mooreBoundaryWitnessOfHomotopy {C D : ChainComplex V ℤ} {f₁ f₂ : C ⟶ D}
    (h : Homotopy f₁ f₂) :
    (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).X 1 :=
  (mooreOneIsoCochainNegOne C D).inv.hom
    (CochainComplex.HomComplex.Cochain.ofHomotopy (negToCochainHomotopy h))

/-- In Mathlib's `δ_ofHomotopy` sign convention (`δ (-1) 0 (ofHomotopy h) = ofHom φ₁ - ofHom φ₂`),
`mooreBoundaryToVertices` sends `mooreBoundaryWitnessOfHomotopy h` to
`homToVertex f₁ - homToVertex f₂`, and sends `-mooreBoundaryWitnessOfHomotopy h` to
`homToVertex f₂ - homToVertex f₁`. -/
theorem mooreBoundaryToVertices_witnessOfHomotopy {C D : ChainComplex V ℤ} {f₁ f₂ : C ⟶ D}
    (h : Homotopy f₁ f₂) :
    (mooreBoundaryToVertices C D).hom (mooreBoundaryWitnessOfHomotopy h) =
      (vertexAddEquivHom C D).symm f₁ - (vertexAddEquivHom C D).symm f₂ := by
  apply (vertexAddEquivHom C D).injective
  rw [(vertexAddEquivHom C D).map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  apply (negToCochainHomAddEquiv C D).injective
  apply (CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C) (negToCochain D)).injective
  apply CochainComplex.HomComplex.Cocycle.ext
  change CochainComplex.HomComplex.Cochain.ofHom
      (negToCochainMap (vertexAddEquivHom C D
        ((mooreBoundaryToVertices C D).hom (mooreBoundaryWitnessOfHomotopy h)))) =
    CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (f₁ - f₂))
  rw [vertexAddEquivHom_mooreBoundaryToVertices]
  have hInv : (mooreOneIsoCochainNegOne C D).hom.hom
      ((mooreOneIsoCochainNegOne C D).inv.hom
        (CochainComplex.HomComplex.Cochain.ofHomotopy (negToCochainHomotopy h))) =
      CochainComplex.HomComplex.Cochain.ofHomotopy (negToCochainHomotopy h) :=
    ConcreteCategory.congr_hom (mooreOneIsoCochainNegOne C D).inv_hom_id _
  change CochainComplex.HomComplex.δ (-1) 0
      ((mooreOneIsoCochainNegOne C D).hom.hom
        ((mooreOneIsoCochainNegOne C D).inv.hom
          (CochainComplex.HomComplex.Cochain.ofHomotopy (negToCochainHomotopy h)))) = _
  rw [hInv, CochainComplex.HomComplex.δ_ofHomotopy, negToCochainMap_sub]
  ext p
  simp

/-- Negated Moore `1`-chain witness producing the endpoint difference `homToVertex f₂ - homToVertex f₁`. -/
theorem mooreBoundaryToVertices_neg_witnessOfHomotopy {C D : ChainComplex V ℤ} {f₁ f₂ : C ⟶ D}
    (h : Homotopy f₁ f₂) :
    (mooreBoundaryToVertices C D).hom (-mooreBoundaryWitnessOfHomotopy h) =
      (vertexAddEquivHom C D).symm f₂ - (vertexAddEquivHom C D).symm f₁ := by
  rw [map_neg, mooreBoundaryToVertices_witnessOfHomotopy, neg_sub]

/-- Two vertices `v₁, v₂ : A_{C, D}_0` differ by an element in the image of the normalized Moore
differential `mooreBoundaryToVertices C D` if and only if their associated chain maps are chain
homotopic. -/
theorem sub_mem_range_mooreBoundaryToVertices_iff_homotopy (C D : ChainComplex V ℤ)
    (v₁ v₂ : (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌)) :
    v₁ - v₂ ∈ (mooreBoundaryToVertices C D).hom.range ↔
      Nonempty (Homotopy (vertexAddEquivHom C D v₁) (vertexAddEquivHom C D v₂)) := by
  constructor
  · rintro ⟨w, hw⟩
    have hEq : vertexAddEquivHom C D ((mooreBoundaryToVertices C D).hom w) =
        vertexAddEquivHom C D v₁ - vertexAddEquivHom C D v₂ := by
      rw [hw, (vertexAddEquivHom C D).map_sub]
    have hδ := vertexAddEquivHom_mooreBoundaryToVertices C D w
    have hOfHomSub : CochainComplex.HomComplex.Cochain.ofHom
        (negToCochainMap (vertexAddEquivHom C D v₁) -
          negToCochainMap (vertexAddEquivHom C D v₂)) =
        CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (vertexAddEquivHom C D v₁)) -
          CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (vertexAddEquivHom C D v₂)) := by
      ext p
      simp
    rw [hEq, negToCochainMap_sub, hOfHomSub] at hδ
    let z : CochainComplex.HomComplex.Cochain (negToCochain C) (negToCochain D) (-1) :=
      (mooreOneIsoCochainNegOne C D).hom.hom w
    have hz : CochainComplex.HomComplex.Cochain.ofHom
        (negToCochainMap (vertexAddEquivHom C D v₁)) =
        CochainComplex.HomComplex.δ (-1) 0 z +
          CochainComplex.HomComplex.Cochain.ofHom
            (negToCochainMap (vertexAddEquivHom C D v₂)) := by
      change _ = CochainComplex.HomComplex.δ (-1) 0 ((mooreOneIsoCochainNegOne C D).hom.hom w) + _
      rw [← hδ, sub_add_cancel]
    let ho := (CochainComplex.HomComplex.Cochain.equivHomotopy
      (negToCochainMap (vertexAddEquivHom C D v₁))
      (negToCochainMap (vertexAddEquivHom C D v₂))).symm ⟨z, hz⟩
    exact ⟨(negToCochainHomotopyEquiv _ _).symm ho⟩
  · rintro ⟨h⟩
    refine ⟨mooreBoundaryWitnessOfHomotopy h, ?_⟩
    rw [mooreBoundaryToVertices_witnessOfHomotopy, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply]

/-- A vertex `v : A_{C, D}_0` lies in the image of `mooreBoundaryToVertices C D` if and only if
its associated chain map `vertexAddEquivHom C D v` is nullhomotopic. -/
theorem mem_range_mooreBoundaryToVertices_iff_homotopy_zero (C D : ChainComplex V ℤ)
    (v : (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌)) :
    v ∈ (mooreBoundaryToVertices C D).hom.range ↔
      Nonempty (Homotopy (vertexAddEquivHom C D v) 0) := by
  simpa only [sub_zero, map_zero] using
    sub_mem_range_mooreBoundaryToVertices_iff_homotopy C D v 0

/-- Under `vertexAddEquivHom`, the actual image of the normalized Moore differential
`mooreBoundaryToVertices C D` coincides with `nullHomotopicSubgroup C D`. -/
theorem map_range_mooreBoundaryToVertices_eq_nullHomotopicSubgroup (C D : ChainComplex V ℤ) :
    AddSubgroup.map (vertexAddEquivHom C D).toAddMonoidHom
      (mooreBoundaryToVertices C D).hom.range = nullHomotopicSubgroup C D := by
  ext f
  simp only [AddSubgroup.mem_map, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    mem_nullHomotopicSubgroup_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_range_mooreBoundaryToVertices_iff_homotopy_zero C D v).1 hv
  · intro hf
    refine ⟨(vertexAddEquivHom C D).symm f, ?_, AddEquiv.apply_symm_apply _ f⟩
    rw [mem_range_mooreBoundaryToVertices_iff_homotopy_zero, AddEquiv.apply_symm_apply]
    exact hf

/-- Dual pullback formulation: pulling `nullHomotopicSubgroup C D` back along `vertexAddEquivHom`
yields `(mooreBoundaryToVertices C D).hom.range`. -/
theorem comap_nullHomotopicSubgroup_eq_range_mooreBoundaryToVertices (C D : ChainComplex V ℤ) :
    AddSubgroup.comap (vertexAddEquivHom C D).toAddMonoidHom (nullHomotopicSubgroup C D) =
      (mooreBoundaryToVertices C D).hom.range := by
  ext v
  exact (mem_range_mooreBoundaryToVertices_iff_homotopy_zero C D v).symm

end MooreBoundaries

/-! ### Section 7: Specialization to bounded finite-free chain complexes of `R`-modules -/

namespace BoundedFiniteFreeChainComplex

variable {R : Type u} [CommRing R]

/-- The simplicial abelian mapping group between two bounded finite-free chain complexes of
`R`-modules. -/
abbrev mappingAbelianGroup (C D : BoundedFiniteFreeChainComplex.{v, u} R) :
    SimplicialObject AddCommGrpCat.{v} :=
  mappingSimplicialAbelianGroup C.complex D.complex

/-- The underlying simplicial set of `mappingAbelianGroup C D`. -/
abbrev mappingSSet (C D : BoundedFiniteFreeChainComplex.{v, u} R) : SSet.{v} :=
  mappingSimplicialSet C.complex D.complex

/-- `mappingSSet C D` is a Kan complex. -/
theorem kanComplex_mappingSSet (C D : BoundedFiniteFreeChainComplex.{v, u} R) :
    (mappingSSet C D).KanComplex :=
  kanComplex_mappingSimplicialSet C.complex D.complex

/-- Exact degree-zero additive equivalence `(mappingAbelianGroup C D)_0 ≃+ (C.complex ⟶ D.complex)`. -/
abbrev vertexAddEquiv (C D : BoundedFiniteFreeChainComplex.{v, u} R) :
    ((mappingAbelianGroup C D).obj (op ⦋0⦌) : Type v) ≃+ (C.complex ⟶ D.complex) :=
  vertexAddEquivHom C.complex D.complex

/-- Image of the normalized Moore differential `N_1 → N_0 ↪ A_0` equals `nullHomotopicSubgroup`. -/
theorem map_range_mooreBoundary_eq_nullHomotopic (C D : BoundedFiniteFreeChainComplex.{v, u} R) :
    AddSubgroup.map (vertexAddEquiv C D).toAddMonoidHom
      (mooreBoundaryToVertices C.complex D.complex).hom.range =
      nullHomotopicSubgroup C.complex D.complex :=
  map_range_mooreBoundaryToVertices_eq_nullHomotopicSubgroup C.complex D.complex

end BoundedFiniteFreeChainComplex

end

end HigherToposTheory.ChainComplexMappingGroups
