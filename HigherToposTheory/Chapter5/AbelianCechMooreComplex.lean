module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Normalizing the actual abelian Čech nerve and its augmentation

A prerequisite for the classical-projectivity part of
[HTT Example 5.5.8.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530) (April 9, 2017,
printed pp. 512–513). The example itself compares projectivity with preservation of geometric
realizations in an ∞-category; that comparison is not proved here.

Let `A` be an abelian category, with no enough-projectives or enough-injectives hypothesis, and
let `f : Arrow A`. Write `B = f.cechNerve` for Mathlib's Čech nerve, whose degree-`n` term is
the wide pullback of `n + 1` copies of `f.hom`.

* In degrees `≥ 2` the normalized Moore complex `N(B)` vanishes (`isZero_X`). Each projection
  survives one of the faces `δ₁`, `δ₂`, which vanish on `N(B)`.
* `N(B)_0 ≅ f.left` through the top-subobject inclusion and the singleton projection
  (`degreeZeroIso`). `N(B)_1 ≅ kernel f.hom` through the second projection, with inverse the
  original pair `(0, kernel.ι f.hom)` (`degreeOneIso`, `kernelToCech`). Under these the
  differential is `kernel.ι f.hom` with positive sign (`d_one_zero`).
* These assemble to `normalizedIso : N(B) ≅ [kernel f.hom ⟶ f.left]`. It is natural on maps of
  original arrows (`normalizedIso_hom_naturality`, `normalizedNatIso`), and `doldKanNIso` states
  it for `Abelian.DoldKan.N`.
* `normalizedAugmentation` normalizes any augmented simplicial object to a chain map to the
  augmentation target in degree zero. For the original `f.augmentedCechNerve` it is `f.hom` in
  degree zero under `normalizedIso` (`cechAugmentation_eq`). It is a quasi-isomorphism exactly
  when `f.hom` is an epimorphism (`quasiIso_cechAugmentation_iff`).
* A finite-limit-preserving functor `H` carries the augmented Čech nerve of `f` to that of
  `H.map f.hom` (`mappedAugmentedCechIso`), so the normalized postcomposed augmentation is a
  quasi-isomorphism exactly when `H.map f.hom` is epi (`quasiIso_mappedAugmentation_iff`).
  For `H = preadditiveCoyoneda.obj (op P)`, the `AddCommGrpCat`-valued `Hom(P, -)`, this gives
  `projective_iff_quasiIso_homCechAugmentation`: `P` is projective exactly when this holds
  for every epimorphism.

The degree-wise wide-pullback arguments follow the sketch on
[Hub #4093](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4093),
adapted from its draft kernel receiver to Mathlib's actual `Arrow.cechNerve` and
`normalizedMooreComplex`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology AlgebraicTopology.NormalizedMooreComplex
open scoped Simplicial
open ZeroObject

universe v u

namespace HigherToposTheory.AbelianCechMooreComplex

noncomputable section

variable {A : Type u} [Category.{v} A] [Abelian A]

section Coordinates

variable (f : Arrow A)

/-- The `j`-th projection of the actual Čech nerve in degree `n`. -/
abbrev proj {n : ℕ} (j : Fin (n + 1)) : f.cechNerve _⦋n⦌ ⟶ f.left :=
  WidePullback.π (fun _ : Fin (n + 1) => f.hom) j

/-- The base projection of the actual Čech nerve in degree `n`. -/
abbrev base (n : ℕ) : f.cechNerve _⦋n⦌ ⟶ f.right :=
  WidePullback.base (fun _ : Fin (n + 1) => f.hom)

@[reassoc (attr := simp)]
theorem proj_hom {n : ℕ} (j : Fin (n + 1)) : proj f j ≫ f.hom = base f n :=
  WidePullback.π_arrow _ j

variable {f} in
theorem hom_ext {W : A} {n : ℕ} {g g' : W ⟶ f.cechNerve _⦋n⦌}
    (h : ∀ j, g ≫ proj f j = g' ≫ proj f j) : g = g' := by
  apply WidePullback.hom_ext _ _ _ h
  rw [← WidePullback.π_arrow _ 0, ← Category.assoc, h 0, Category.assoc]

@[reassoc (attr := simp)]
theorem δ_proj {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    f.cechNerve.δ i ≫ proj f j = proj f (i.succAbove j) := by
  simp [SimplicialObject.δ]
  rfl

end Coordinates

section Moore

variable (f : Arrow A)

/-- The normalized Moore complex `N(B)` of the actual Čech nerve `B`. -/
abbrev moore : ChainComplex A ℕ := (normalizedMooreComplex A).obj f.cechNerve

/-- The subobject inclusion `N(B)_n ⟶ B_n`. -/
abbrev incl (n : ℕ) : (moore f).X n ⟶ f.cechNerve _⦋n⦌ := (objX f.cechNerve n).arrow

theorem incl_δ (n : ℕ) (i : Fin (n + 1)) :
    incl f (n + 1) ≫ f.cechNerve.δ i.succ = 0 := by
  apply (kernelSubobject_factors_iff _ _).1
  exact Subobject.finset_inf_arrow_factors Finset.univ
    (fun k : Fin (n + 1) => kernelSubobject (f.cechNerve.δ k.succ)) i (by simp)

theorem incl_proj_eq_zero (n : ℕ) (j : Fin (n + 3)) :
    incl f (n + 2) ≫ proj f j = 0 := by
  let i1 : Fin (n + 3) := ⟨1, by omega⟩
  let i2 : Fin (n + 3) := ⟨2, by omega⟩
  have key : ∀ (i : Fin (n + 2)) (k : Fin (n + 2)),
      incl f (n + 2) ≫ proj f (i.succ.succAbove k) = 0 := by
    intro i k
    rw [← δ_proj, ← Category.assoc, incl_δ, zero_comp]
  by_cases hj : j = i1
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := i2)
      (by rw [hj]; simp [i1, i2, Fin.ext_iff])
    rw [← hk]
    exact key ⟨1, by omega⟩ k
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := i1) hj
    rw [← hk]
    exact key 0 k

theorem isZero_X (n : ℕ) : IsZero ((moore f).X (n + 2)) := by
  have : IsZero (objX f.cechNerve (n + 2) : A) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (objX f.cechNerve (n + 2)).arrow).1
    rw [Category.id_comp, zero_comp]
    exact hom_ext fun j => by rw [zero_comp]; exact incl_proj_eq_zero f n j
  exact this

end Moore

section LowDegrees

variable (f : Arrow A)

instance (n : ℕ) : Mono (incl f n) :=
  show Mono (objX f.cechNerve n).arrow from inferInstance

instance : IsIso (incl f 0) :=
  show IsIso (⊤ : Subobject (f.cechNerve _⦋0⦌)).arrow from inferInstance

theorem incl_d (n : ℕ) :
    (moore f).d (n + 1) n ≫ incl f n = incl f (n + 1) ≫ f.cechNerve.δ 0 := by
  rw [normalizedMooreComplex_objD]
  rcases n with _ | n
  · change (incl f 1 ≫ f.cechNerve.δ 0 ≫ inv (incl f 0)) ≫ incl f 0 = _
    simp
  · simp only [objD]
    apply Subobject.factorThru_arrow

/-- The singleton wide pullback in degree zero is the original domain. -/
def cechZeroIso : f.cechNerve _⦋0⦌ ≅ f.left where
  hom := proj f 0
  inv := WidePullback.lift (objs := fun _ : Fin 1 => f.left) (arrows := fun _ => f.hom)
    f.hom (fun _ => 𝟙 f.left) (by simp)
  hom_inv_id := hom_ext fun j => by
    rw [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp,
      Fin.fin_one_eq_zero j]
  inv_hom_id := WidePullback.lift_π _ _ _ _ _

/-- The degree-zero term of the normalized Čech complex is the original domain, through the
inclusion of the top subobject followed by the singleton wide-pullback projection. -/
def degreeZeroIso : (moore f).X 0 ≅ f.left :=
  asIso (incl f 0) ≪≫ cechZeroIso f

theorem degreeZeroIso_hom : (degreeZeroIso f).hom = incl f 0 ≫ proj f 0 := rfl

theorem incl_one_proj_zero : incl f 1 ≫ proj f 0 = 0 := by
  have h := congrArg (· ≫ proj f 0) (incl_δ f 0 0)
  simpa using h

/-- The original pair `(0, kernel.ι f.hom)`, as a map into the Čech nerve in degree one. -/
def kernelToCech : kernel f.hom ⟶ f.cechNerve _⦋1⦌ :=
  WidePullback.lift (objs := fun _ : Fin 2 => f.left) (arrows := fun _ => f.hom) 0
    (fun j => if j = 0 then 0 else kernel.ι f.hom) (fun j => by split <;> simp)

@[reassoc (attr := simp)]
theorem kernelToCech_proj_zero : kernelToCech f ≫ proj f 0 = 0 := by
  simp [kernelToCech, proj]

@[reassoc (attr := simp)]
theorem kernelToCech_proj_one : kernelToCech f ≫ proj f 1 = kernel.ι f.hom := by
  simp [kernelToCech, proj]

theorem kernelToCech_factors : (objX f.cechNerve 1).Factors (kernelToCech f) := by
  rw [objX_add_one, Subobject.finset_inf_factors]
  intro i _
  apply kernelSubobject_factors
  apply hom_ext
  intro j
  rw [Category.assoc, δ_proj, zero_comp, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  exact kernelToCech_proj_zero f

/-- The second projection on the degree-one normalized term, as a map to the kernel. -/
def degreeOneHom : (moore f).X 1 ⟶ kernel f.hom :=
  kernel.lift f.hom (incl f 1 ≫ proj f 1) (by
    rw [Category.assoc, proj_hom, ← proj_hom f 0, ← Category.assoc, incl_one_proj_zero,
      zero_comp])

/-- The original pair `(0, kernel.ι f.hom)`, factored through the degree-one normalized term. -/
def degreeOneInv : kernel f.hom ⟶ (moore f).X 1 :=
  Subobject.factorThru _ (kernelToCech f) (kernelToCech_factors f)

@[reassoc (attr := simp)]
theorem degreeOneHom_ι : degreeOneHom f ≫ kernel.ι f.hom = incl f 1 ≫ proj f 1 :=
  kernel.lift_ι _ _ _

@[reassoc (attr := simp)]
theorem degreeOneInv_incl : degreeOneInv f ≫ incl f 1 = kernelToCech f :=
  Subobject.factorThru_arrow _ _ _

/-- The degree-one term of the normalized Čech complex is the kernel of the original arrow:
the second projection on one side, the original pair `(0, kernel.ι f.hom)` on the other. -/
def degreeOneIso : (moore f).X 1 ≅ kernel f.hom where
  hom := degreeOneHom f
  inv := degreeOneInv f
  hom_inv_id := by
    apply (cancel_mono (incl f 1)).1
    rw [Category.assoc, degreeOneInv_incl, Category.id_comp]
    apply hom_ext
    intro j
    fin_cases j
    · simp [incl_one_proj_zero]
    · simp
  inv_hom_id := by
    apply (cancel_mono (kernel.ι f.hom)).1
    rw [Category.assoc, degreeOneHom_ι, degreeOneInv_incl_assoc, Category.id_comp]
    exact kernelToCech_proj_one f

theorem degreeOneIso_hom : (degreeOneIso f).hom = degreeOneHom f := rfl

theorem degreeOneIso_inv : (degreeOneIso f).inv = degreeOneInv f := rfl

/-- Under the degree-one and degree-zero identifications the Moore differential is the kernel
inclusion itself, with positive sign. -/
theorem d_one_zero : (degreeOneIso f).inv ≫ (moore f).d 1 0 ≫ (degreeZeroIso f).hom =
    kernel.ι f.hom := by
  rw [degreeZeroIso_hom, reassoc_of% incl_d f 0, degreeOneIso_inv, degreeOneInv_incl_assoc,
    δ_proj]
  exact kernelToCech_proj_one f

end LowDegrees

section TwoTerm

variable (f : Arrow A)

/-- The terms of the two-term complex `kernel f.hom ⟶ f.left`, with `f.left` in degree zero. -/
def twoTermX : ℕ → A
  | 0 => f.left
  | 1 => kernel f.hom
  | _ + 2 => (0 : A)

/-- The differentials of the two-term complex: the kernel inclusion, then zero. -/
def twoTermD : ∀ n : ℕ, twoTermX f (n + 1) ⟶ twoTermX f n
  | 0 => kernel.ι f.hom
  | _ + 1 => 0

/-- The two-term chain complex `⋯ → 0 → kernel f.hom → f.left`, with `f.left` in degree zero
and the kernel inclusion as its only nonzero differential. -/
def twoTerm : ChainComplex A ℕ :=
  ChainComplex.of (twoTermX f) (twoTermD f) (by
    rintro (_ | n) <;> exact zero_comp)

theorem twoTerm_d_one_zero : (twoTerm f).d 1 0 = kernel.ι f.hom :=
  ChainComplex.of_d (twoTermX f) (twoTermD f) 0

variable {f} {g h : Arrow A}

/-- The components of the map of two-term complexes induced by a map of arrows. -/
def twoTermMapF (φ : f ⟶ g) : ∀ n : ℕ, twoTermX f n ⟶ twoTermX g n
  | 0 => φ.left
  | 1 => kernel.map f.hom g.hom φ.left φ.right φ.w.symm
  | _ + 2 => 0

/-- The map of two-term complexes induced by a map of arrows: `φ.left` in degree zero and
the induced map of kernels in degree one. -/
def twoTermMap (φ : f ⟶ g) : twoTerm f ⟶ twoTerm g :=
  ChainComplex.ofHom (X := twoTerm f) (Y := twoTerm g) (twoTermMapF φ) (by
    intro n
    dsimp only [twoTerm]
    rw [ChainComplex.of_d, ChainComplex.of_d]
    rcases n with _ | _ | n
    · exact kernel.lift_ι _ _ _
    · exact (comp_zero).trans (zero_comp).symm
    · exact (comp_zero).trans (zero_comp).symm)

theorem twoTermMap_f_zero (φ : f ⟶ g) : (twoTermMap φ).f 0 = φ.left := rfl

theorem twoTermMap_f_one (φ : f ⟶ g) :
    (twoTermMap φ).f 1 = kernel.map f.hom g.hom φ.left φ.right φ.w.symm := rfl

theorem isZero_twoTerm_X (f : Arrow A) (n : ℕ) : IsZero ((twoTerm f).X (n + 2)) :=
  isZero_zero A

variable (A) in
/-- The two-term complex, as a functor on arrows. -/
def twoTermFunctor : Arrow A ⥤ ChainComplex A ℕ where
  obj := twoTerm
  map := twoTermMap
  map_id f := by
    ext (_ | _ | n)
    · rfl
    · refine (cancel_mono (kernel.ι f.hom)).1 ?_
      change kernel.map f.hom f.hom (𝟙 _) (𝟙 _) (by simp) ≫ kernel.ι f.hom = 𝟙 _ ≫ kernel.ι f.hom
      simp
    · exact (isZero_twoTerm_X f n).eq_of_src _ _
  map_comp {f g h} φ ψ := by
    ext (_ | _ | n)
    · rfl
    · refine (cancel_mono (kernel.ι h.hom)).1 ?_
      change kernel.map f.hom h.hom _ _ (φ ≫ ψ).w.symm ≫ kernel.ι h.hom =
        (kernel.map f.hom g.hom _ _ φ.w.symm ≫ kernel.map g.hom h.hom _ _ ψ.w.symm) ≫
          kernel.ι h.hom
      simp
    · exact (isZero_twoTerm_X f n).eq_of_src _ _

end TwoTerm

section Normalization

variable (f : Arrow A)

/-- The degreewise identification of the normalized Čech complex with the two-term complex. -/
def componentIso : ∀ n : ℕ, (moore f).X n ≅ (twoTerm f).X n
  | 0 => degreeZeroIso f
  | 1 => degreeOneIso f
  | n + 2 => (isZero_X f n).iso (isZero_twoTerm_X f n)

/-- **Normalization of the actual Čech nerve.** The normalized Moore complex of the Čech nerve
of `f` is the two-term complex `kernel f.hom ⟶ f.left`, with the kernel inclusion (positive
sign) as differential. -/
def normalizedIso : moore f ≅ twoTerm f :=
  HomologicalComplex.Hom.isoOfComponents (componentIso f) (by
    intro i j (hij : j + 1 = i)
    subst hij
    rcases j with _ | j
    · have h : (degreeOneIso f).hom ≫ kernel.ι f.hom =
          (moore f).d 1 0 ≫ (degreeZeroIso f).hom := by
        rw [← d_one_zero f, Iso.hom_inv_id_assoc]
      change (degreeOneIso f).hom ≫ (twoTerm f).d 1 0 = (moore f).d 1 0 ≫ (degreeZeroIso f).hom
      rw [twoTerm_d_one_zero]
      exact h
    · exact (isZero_X f j).eq_of_src _ _)

theorem normalizedIso_hom_f_zero : (normalizedIso f).hom.f 0 = incl f 0 ≫ proj f 0 := rfl

theorem normalizedIso_hom_f_one_ι :
    (normalizedIso f).hom.f 1 ≫ kernel.ι f.hom = incl f 1 ≫ proj f 1 :=
  degreeOneHom_ι f

theorem normalizedIso_inv_f_one_incl : (normalizedIso f).inv.f 1 ≫ incl f 1 = kernelToCech f :=
  degreeOneInv_incl f

/-- The same isomorphism, stated for the Dold–Kan functor `N`. -/
def doldKanNIso : Abelian.DoldKan.N.obj f.cechNerve ≅ twoTerm f :=
  normalizedIso f

variable {f} {g : Arrow A}

@[reassoc]
theorem map_f_incl (φ : f ⟶ g) (n : ℕ) :
    ((normalizedMooreComplex A).map (Arrow.mapCechNerve φ)).f n ≫ incl g n =
      incl f n ≫ (Arrow.mapCechNerve φ).app (op ⦋n⦌) := by
  simp only [normalizedMooreComplex_map, NormalizedMooreComplex.map_f]
  apply Subobject.factorThru_arrow

@[reassoc (attr := simp)]
theorem mapCechNerve_proj (φ : f ⟶ g) {n : ℕ} (j : Fin (n + 1)) :
    (Arrow.mapCechNerve φ).app (op ⦋n⦌) ≫ proj g j = proj f j ≫ φ.left :=
  WidePullback.lift_π _ _ _ _ _

@[reassoc (attr := simp)]
theorem mapCechNerve_base (φ : f ⟶ g) (n : ℕ) :
    (Arrow.mapCechNerve φ).app (op ⦋n⦌) ≫ base g n = base f n ≫ φ.right :=
  WidePullback.lift_base _ _ _ _

/-- Naturality of the normalization on maps of original arrows. -/
@[reassoc]
theorem normalizedIso_hom_naturality (φ : f ⟶ g) :
    (normalizedMooreComplex A).map (Arrow.mapCechNerve φ) ≫ (normalizedIso g).hom =
      (normalizedIso f).hom ≫ twoTermMap φ := by
  ext (_ | _ | n)
  · change _ ≫ incl g 0 ≫ proj g 0 = (incl f 0 ≫ proj f 0) ≫ φ.left
    rw [map_f_incl_assoc, mapCechNerve_proj, Category.assoc]
  · refine (cancel_mono (kernel.ι g.hom)).1 ?_
    change (_ ≫ degreeOneHom g) ≫ kernel.ι g.hom =
      (degreeOneHom f ≫ kernel.map f.hom g.hom _ _ φ.w.symm) ≫ kernel.ι g.hom
    rw [Category.assoc, degreeOneHom_ι, map_f_incl_assoc, mapCechNerve_proj, Category.assoc,
      kernel.lift_ι, degreeOneHom_ι_assoc]
  · exact (isZero_X f n).eq_of_src _ _

variable (A) in
/-- The normalization, as a natural isomorphism of functors on arrows. -/
def normalizedNatIso :
    SimplicialObject.cechNerve ⋙ normalizedMooreComplex A ≅ twoTermFunctor A :=
  NatIso.ofComponents normalizedIso normalizedIso_hom_naturality

end Normalization

section Augmentation

/-- The chain map from the normalized Moore complex of an augmented simplicial object to its
augmentation target, placed in degree zero: the top-subobject inclusion followed by the
original degree-zero augmentation. -/
def normalizedAugmentation (X : SimplicialObject.Augmented A) :
    (normalizedMooreComplex A).obj X.left ⟶ (ChainComplex.single₀ A).obj X.right :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨(objX X.left 0).arrow ≫ X.hom.app (op ⦋0⦌), by
    have hδ : ∀ i : Fin 2, X.left.δ i ≫ X.hom.app (op ⦋0⦌) = X.hom.app (op ⦋1⦌) := fun i =>
      (X.hom.naturality (SimplexCategory.δ i).op).trans (Category.comp_id _)
    have : IsIso (objX X.left 0).arrow :=
      show IsIso (⊤ : Subobject (X.left _⦋0⦌)).arrow from inferInstance
    have h1 : (objX X.left 1).arrow ≫ X.left.δ 1 = 0 := by
      apply (kernelSubobject_factors_iff _ _).1
      exact Subobject.finset_inf_arrow_factors Finset.univ
        (fun k : Fin 1 => kernelSubobject (X.left.δ k.succ)) 0 (by simp)
    rw [normalizedMooreComplex_objD]
    change ((objX X.left 1).arrow ≫ X.left.δ 0 ≫ inv (objX X.left 0).arrow) ≫
      (objX X.left 0).arrow ≫ X.hom.app (op ⦋0⦌) = 0
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [hδ 0, ← hδ 1, reassoc_of% h1, zero_comp]⟩

theorem normalizedAugmentation_f_zero (X : SimplicialObject.Augmented A) :
    (normalizedAugmentation X).f 0 = (objX X.left 0).arrow ≫ X.hom.app (op ⦋0⦌) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The normalized augmentation is natural for maps of augmented simplicial objects. -/
@[reassoc]
theorem normalizedAugmentation_naturality {X Y : SimplicialObject.Augmented A} (η : X ⟶ Y) :
    (normalizedMooreComplex A).map η.left ≫ normalizedAugmentation Y =
      normalizedAugmentation X ≫ (ChainComplex.single₀ A).map η.right := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  change ((normalizedMooreComplex A).map η.left).f 0 ≫ (normalizedAugmentation Y).f 0 =
    (normalizedAugmentation X).f 0 ≫ ((ChainComplex.single₀ A).map η.right).f 0
  rw [normalizedAugmentation_f_zero, normalizedAugmentation_f_zero,
    ChainComplex.single₀_map_f_zero]
  simp only [normalizedMooreComplex_map, NormalizedMooreComplex.map_f]
  erw [Subobject.factorThru_arrow_assoc]
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (SimplicialObject.Augmented.w₀ η)).trans (Category.assoc _ _ _).symm)

variable (f : Arrow A)

/-- The normalization of the original augmentation of the Čech nerve. -/
abbrev cechAugmentation : moore f ⟶ (ChainComplex.single₀ A).obj f.right :=
  normalizedAugmentation f.augmentedCechNerve

/-- The augmentation of the two-term complex: the original arrow in degree zero. -/
def twoTermAugmentation : twoTerm f ⟶ (ChainComplex.single₀ A).obj f.right :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨f.hom, by
    rw [twoTerm_d_one_zero]
    exact kernel.condition f.hom⟩

theorem twoTermAugmentation_f_zero : (twoTermAugmentation f).f 0 = f.hom :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- Under the normalization isomorphism, the normalized original augmentation is `f.hom` in
degree zero. -/
theorem cechAugmentation_eq :
    cechAugmentation f = (normalizedIso f).hom ≫ twoTermAugmentation f := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (cechAugmentation f).f 0 = (normalizedIso f).hom.f 0 ≫ (twoTermAugmentation f).f 0
  rw [normalizedAugmentation_f_zero, twoTermAugmentation_f_zero, normalizedIso_hom_f_zero]
  exact (by rw [Category.assoc, proj_hom] :
    (incl f 0 ≫ proj f 0) ≫ f.hom = incl f 0 ≫ base f 0).symm

theorem quasiIsoAt_twoTermAugmentation_succ (n : ℕ) :
    QuasiIsoAt (twoTermAugmentation f) (n + 1) := by
  rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
  rcases n with _ | n
  · rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
    rw [ShortComplex.exact_iff_mono _ ((isZero_twoTerm_X f 0).eq_of_src _ _)]
    change Mono ((twoTerm f).d 1 0)
    rw [twoTerm_d_one_zero]
    exact (show Mono (kernel.ι f.hom) from inferInstance)
  · exact HomologicalComplex.ExactAt.of_isZero (isZero_twoTerm_X f n)

theorem quasiIsoAt_twoTermAugmentation_zero_iff :
    QuasiIsoAt (twoTermAugmentation f) 0 ↔ Epi f.hom := by
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
    ((twoTerm f).shape 0 0 (by simp))
    ((HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 f.right 1
      (by simp)).eq_of_src _ _)
    (((ChainComplex.single₀ A).obj f.right).shape 0 0 (by simp))]
  refine Iff.trans
    (b := (ShortComplex.mk _ _ (kernel.condition f.hom)).Exact ∧ Epi f.hom) ?_ ?_
  · exact ShortComplex.exact_and_epi_g_iff_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          simp [twoTerm_d_one_zero]
          exact (Category.id_comp _).trans (Category.comp_id _).symm)
        (by
          simp [twoTermAugmentation_f_zero]
          exact (Category.id_comp _).trans (Category.comp_id _).symm))
  exact ⟨fun h => h.2, fun h => ⟨ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f.hom), h⟩⟩

theorem quasiIso_twoTermAugmentation_iff : QuasiIso (twoTermAugmentation f) ↔ Epi f.hom := by
  rw [quasiIso_iff]
  refine ⟨fun h => (quasiIsoAt_twoTermAugmentation_zero_iff f).1 (h 0), fun h n => ?_⟩
  rcases n with _ | n
  · exact (quasiIsoAt_twoTermAugmentation_zero_iff f).2 h
  · exact quasiIsoAt_twoTermAugmentation_succ f n

/-- **The normalized original augmentation is a quasi-isomorphism exactly when the original
arrow is an epimorphism.** -/
theorem quasiIso_cechAugmentation_iff : QuasiIso (cechAugmentation f) ↔ Epi f.hom := by
  rw [cechAugmentation_eq, quasiIso_iff_comp_left, quasiIso_twoTermAugmentation_iff]

end Augmentation

section Postcomposition

variable {A' : Type*} [Category* A'] [Abelian A'] (H : A ⥤ A') [PreservesFiniteLimits H]
variable (f : Arrow A)

/-- A finite-limit-preserving functor carries the degree-`n` wide pullback of the Čech nerve of
`f` to the degree-`n` wide pullback of the Čech nerve of `H.map f.hom`. -/
def pbIso (n : ℕ) : H.obj (f.cechNerve _⦋n⦌) ≅ (H.mapArrow.obj f).cechNerve _⦋n⦌ :=
  preservesLimitIso H (WidePullbackShape.wideCospan f.right (fun _ : Fin (n + 1) => f.left)
      fun _ => f.hom) ≪≫
    HasLimit.isoOfNatIso (WidePullbackShape.diagramIsoWideCospan _)

@[reassoc (attr := simp)]
theorem pbIso_hom_proj {n : ℕ} (j : Fin (n + 1)) :
    (pbIso H f n).hom ≫ proj (H.mapArrow.obj f) j = H.map (proj f j) := by
  simp [pbIso, proj, WidePullback.π, WidePullbackShape.diagramIsoWideCospan]

@[reassoc (attr := simp)]
theorem pbIso_hom_base (n : ℕ) :
    (pbIso H f n).hom ≫ base (H.mapArrow.obj f) n = H.map (base f n) := by
  simp [pbIso, base, WidePullback.base, WidePullbackShape.diagramIsoWideCospan]

@[reassoc (attr := simp)]
theorem cechNerve_map_proj {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (j : Fin (n.unop.len + 1)) :
    f.cechNerve.map g ≫ proj (n := n.unop.len) f j =
      proj (n := m.unop.len) f (g.unop.toOrderHom j) :=
  WidePullback.lift_π _ _ _ _ _

/-- Degreewise postcomposition of the actual Čech nerve of `f` with `H` is the Čech nerve of
`H.map f.hom`. -/
def mappedCechIso : f.cechNerve ⋙ H ≅ (H.mapArrow.obj f).cechNerve :=
  NatIso.ofComponents (fun n => pbIso H f n.unop.len) (by
    intro m n g
    apply hom_ext
    intro j
    simp only [Functor.comp_map, Category.assoc, pbIso_hom_proj, ← H.map_comp,
      cechNerve_map_proj])

/-- The same comparison for the augmented Čech nerves, with the identity on the augmentation
target `H.obj f.right`. -/
def mappedAugmentedCechIso :
    (SimplicialObject.Augmented.whiskeringObj A A' H).obj f.augmentedCechNerve ≅
      (H.mapArrow.obj f).augmentedCechNerve :=
  Comma.isoMk (mappedCechIso H f) (Iso.refl _) (by
    ext n
    change (pbIso H f n.unop.len).hom ≫ base (H.mapArrow.obj f) n.unop.len =
      (H.map (base f n.unop.len) ≫ 𝟙 _) ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact pbIso_hom_base H f n.unop.len)

/-- After postcomposition with a finite-limit-preserving functor `H`, the normalized original
augmentation of the Čech nerve of `f` is a quasi-isomorphism exactly when `H.map f.hom` is an
epimorphism. -/
theorem quasiIso_mappedAugmentation_iff :
    QuasiIso (normalizedAugmentation
        ((SimplicialObject.Augmented.whiskeringObj A A' H).obj f.augmentedCechNerve)) ↔
      Epi (H.map f.hom) := by
  have : IsIso (mappedAugmentedCechIso H f).hom.left :=
    inferInstanceAs (IsIso (mappedCechIso H f).hom)
  have : IsIso (mappedAugmentedCechIso H f).hom.right := inferInstanceAs (IsIso (𝟙 _))
  rw [← quasiIso_iff_comp_right _
      ((ChainComplex.single₀ A').map (mappedAugmentedCechIso H f).hom.right),
    ← normalizedAugmentation_naturality, quasiIso_iff_comp_left]
  exact quasiIso_cechAugmentation_iff (H.mapArrow.obj f)

end Postcomposition

section Projectivity

/-- **Classical projectivity test on actual Čech nerves.** An object `P` is projective exactly
when, for every epimorphism `e`, postcomposing the actual augmented Čech nerve of `e` with the
abelian-group-valued `Hom(P, -)` and normalizing gives a quasi-isomorphism onto `Hom(P, N)` in
degree zero. -/
theorem projective_iff_quasiIso_homCechAugmentation (P : A) :
    Projective P ↔ ∀ ⦃M N : A⦄ (e : M ⟶ N) [Epi e],
      QuasiIso (normalizedAugmentation
        ((SimplicialObject.Augmented.whiskeringObj A AddCommGrpCat.{v}
          (preadditiveCoyoneda.obj (op P))).obj (Arrow.mk e).augmentedCechNerve)) := by
  rw [Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj]
  constructor
  · intro h M N e _
    rw [quasiIso_mappedAugmentation_iff]
    exact (preadditiveCoyoneda.obj (op P)).map_epi e
  · intro h
    exact ⟨fun e _ => (quasiIso_mappedAugmentation_iff _ (Arrow.mk e)).1 (h e)⟩

end Projectivity

end

end HigherToposTheory.AbelianCechMooreComplex
