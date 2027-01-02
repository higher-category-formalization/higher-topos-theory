module

public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Bases
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Four-point Alexandrov crown: continuous maps versus two-sheeted monodromy

[HTT Remark 7.1.0.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=708) (April 9, 2017,
printed p. 690) warns that when `X` is not paracompact in Lurie's convention (which includes
Hausdorff), the comparison map `[X, |K|] → π₀(p_* p^* K)` of HTT Theorem 7.1.0.1 need not be
bijective.

This module constructs an explicit finite-site witness:

* `P` is the four-point poset `{a, b, c, d}` with comparabilities `a < c`, `a < d`, `b < c`,
  `b < d`, equipped with its upper Alexandrov topology (open sets are upper sets). Its principal
  opens `Ici x` form a topological basis (`principal_basis`); `Ici a` and `Ici b` cover `P`
  (`two_chart_cover`) with two-point overlap `{c, d}` (`chart_overlap`).
* Every continuous map `P → T` into a `T₁` space is constant (`every_map_constant`). In
  particular `P` fails `T₁` (`not_T1`), and for any path-connected `T₁` target `T` the
  topological homotopy-class quotient `Quot (@ContinuousMap.Homotopic P T _ _)` is a subsingleton
  (`homotopy_classes_subsingleton`). (Note that `P` is finite, so it satisfies Mathlib's
  separation-free `ParacompactSpace` axiom; it fails Lurie's paracompact-Hausdorff convention.)
* Viewing `P` as a category via its partial order and taking `B` to be the genuine one-object
  groupoid `B C₂` (morphisms `Bool`, composition `xor`), `components` gives an explicit equivalence
  `SSet.π₀ (nerve (P ⥤ B)) ≃ Bool`. Every functor `F : P ⥤ B` is naturally isomorphic to the
  normal form `norm (parity (edges F))` (`normIso`), and any natural transformation between normal
  forms forces equality of their monodromy labels (`norm_hom_eq`, `iso_iff`).
* Consequently, no function `Quot (@ContinuousMap.Homotopic P T _ _) → SSet.π₀ (nerve (P ⥤ B))`
  can be surjective (`comparison_not_surjective`).
* The functor classes correspond to genuine local data on the topology of `P`: compatible sheet
  families (`Sections F U`) satisfy functorial restriction (`restrict_refl`, `restrict_comp`) and
  unique gluing on every open cover (`unique_gluing`), are naturally trivialized over every subset
  of a principal open `Ici x` (`chart`, `chart_natural`) with two distinct sections over each
  `Ici x` (`localTrivial`, `principal_sheets_distinct`), yet the twisted system `norm true` admits
  no global section (`twisted_no_global`) while `norm false` admits both constant global sections
  (`untwisted_global`).

## Scope boundary

The Lean theorem here is the impossibility of a surjection from the topological homotopy-class
quotient (for any path-connected `T₁` target) to `SSet.π₀ (nerve (P ⥤ B))`, together with the
sheaf/torsor gluing and local-triviality structure on `P`. Identifying `SSet.π₀ (nerve (P ⥤ B))`
with global sections `π₀(p_* p^* (B C₂))` in the Book's abstract `Shv(P)` and realizing `N(B C₂)`
in the Book's topological model are mathematical interpretations outside this module; `7.1.0.2`
remains `planned` in `docs/ledger.csv`.
-/

public section

open Set TopologicalSpace CategoryTheory

namespace HigherToposTheory.AlexandrovCrown

/-! ### The four-point Alexandrov crown -/

/-- The four-point crown poset `{a, b, c, d}` with minimal points `a, b` and maximal points `c, d`. -/
inductive P where
  | a
  | b
  | c
  | d
  deriving DecidableEq

open P

/-- The partial order relation on `P`: `a ≤ c`, `a ≤ d`, `b ≤ c`, `b ≤ d`, and identities. -/
@[expose] def rel : P → P → Prop
  | a, c | a, d | b, c | b, d => True
  | x, y => x = y

instance : PartialOrder P where
  le := rel
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp [rel]
  le_antisymm x y := by cases x <;> cases y <;> simp [rel]

/-- The upper Alexandrov topology on `P`, whose open subsets are upper sets. -/
instance : TopologicalSpace P where
  IsOpen := IsUpperSet
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht _ _ hxy hx := ⟨hs hxy hx.1, ht hxy hx.2⟩
  isOpen_sUnion _ hs _ _ hxy hx := by
    obtain ⟨s, hs', h⟩ := hx
    exact ⟨s, hs', hs s hs' hxy h⟩

/-- Each principal upper set `Ici x` is the smallest open neighborhood of `x`. -/
theorem principal_minimal (x : P) :
    IsOpen (Ici x) ∧ ∀ U : Set P, IsOpen U → x ∈ U → Ici x ⊆ U :=
  ⟨fun _ _ hxy hx ↦ le_trans hx hxy, fun _ hU hx _ hz ↦ hU hz hx⟩

/-- The principal opens `Ici x` form a topological basis for `P`. -/
theorem principal_basis : IsTopologicalBasis (range (Ici : P → Set P)) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨x, rfl⟩; exact (principal_minimal x).1
  · intro x U hx hU
    exact ⟨Ici x, ⟨x, rfl⟩, (le_refl x : x ≤ x), (principal_minimal x).2 U hU hx⟩

/-- Every open cover of a principal open `Ici x` contains `Ici x` itself. -/
theorem cover_principal {ι : Type*} (x : P) (s : ι → Set P)
    (ho : ∀ i, IsOpen (s i)) (hu : (⋃ i, s i) = Ici x) : ∃ i, s i = Ici x := by
  have hx : x ∈ ⋃ i, s i := hu.symm ▸ (show x ∈ Ici x from (le_refl x : x ≤ x))
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact ⟨i, Subset.antisymm (hu ▸ subset_iUnion s i) ((principal_minimal x).2 _ (ho i) hi)⟩

/-- Any continuous map from `P` to a `T₁` space identifies comparable points. -/
theorem comparable_equal {T : Type*} [TopologicalSpace T] [T1Space T]
    {f : P → T} (hf : Continuous f) {x y : P} (h : x ≤ y) : f x = f y := by
  have hs : Specializes y x := specializes_iff_forall_open.mpr (fun U hU hx ↦ hU h hx)
  exact (hs.map hf).eq.symm

/-- Every continuous map from `P` to a `T₁` space is constant. -/
theorem every_map_constant {T : Type*} [TopologicalSpace T] [T1Space T]
    {f : P → T} (hf : Continuous f) : ∀ x, f x = f a := by
  have ac : f a = f c := comparable_equal hf (show a ≤ c from trivial)
  have bc : f b = f c := comparable_equal hf (show b ≤ c from trivial)
  have ad : f a = f d := comparable_equal hf (show a ≤ d from trivial)
  intro x; cases x
  · rfl
  · exact bc.trans ac.symm
  · exact ac.symm
  · exact ad.symm

/-- The four-point Alexandrov crown `P` is not a `T₁` space (and hence not Hausdorff). -/
theorem not_T1 : ¬ T1Space P := by
  intro h
  have hc := every_map_constant (f := id) continuous_id b
  cases hc

/-! ### The one-object groupoid `B C₂` and functor-groupoid components -/

/-- The single object of the groupoid `B C₂`. -/
inductive B where
  | star

/-- The one-object groupoid `B C₂` with morphisms `Bool` and composition `xor`. -/
instance : Groupoid B where
  Hom _ _ := Bool
  id _ := false
  comp f g := f ^^ g
  inv f := f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl
  inv_comp f := by cases f <;> rfl
  comp_inv f := by cases f <;> rfl

/-- View a morphism in `B` as its underlying `Bool`. -/
@[expose] def val {x y : B} (f : x ⟶ y) : Bool := f

/-- The poset morphism `x ⟶ y` induced by `x ≤ y`. -/
@[expose] def edge (x y : P) (h : x ≤ y) : x ⟶ y := homOfLE h

/-- The four non-identity edge labels of a functor `P ⥤ B`. -/
structure Edges where
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool

/-- Evaluate an `Edges` quadruple on any pair of points in `P`, returning `false` off the four
strict comparabilities. -/
@[expose] def lab (e : Edges) : P → P → Bool
  | a, c => e.ac
  | a, d => e.ad
  | b, c => e.bc
  | b, d => e.bd
  | _, _ => false

/-- The functor `P ⥤ B` specified by its four non-identity edge labels. -/
@[expose] def system (e : Edges) : P ⥤ B where
  obj _ := .star
  map {x y} _ := lab e x y
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    have hxy : rel x y := leOfHom f
    have hyz : rel y z := leOfHom g
    change lab e x z = (lab e x y ^^ lab e y z)
    cases x <;> cases y <;> cases z <;> simp_all [rel, lab]

/-- Extract the four non-identity edge labels of a functor `F : P ⥤ B`. -/
@[expose] def edges (F : P ⥤ B) : Edges :=
  ⟨val (F.map (edge a c trivial)), val (F.map (edge a d trivial)),
   val (F.map (edge b c trivial)), val (F.map (edge b d trivial))⟩

/-- The square monodromy (total XOR parity) of the four non-identity edge labels. -/
@[expose] def parity (e : Edges) : Bool := e.ac ^^ e.ad ^^ e.bc ^^ e.bd

/-- The normal-form functor `P ⥤ B` with three trivial edges and fourth edge `s`. -/
@[expose] def norm (s : Bool) : P ⥤ B := system ⟨false, false, false, s⟩

/-- The normal form `norm s` has monodromy parity `s`. -/
theorem norm_parity (s : Bool) : parity (edges (norm s)) = s := by cases s <;> rfl

/-- Every morphism value of `F : P ⥤ B` agrees with `lab (edges F)`. -/
theorem map_lab (F : P ⥤ B) {x y : P} (f : x ⟶ y) : val (F.map f) = lab (edges F) x y := by
  have l : rel x y := leOfHom f
  have hid (z : P) (g : z ⟶ z) : val (F.map g) = false := by
    have h : g = 𝟙 z := Subsingleton.elim _ _
    rw [h, F.map_id]; rfl
  cases x <;> cases y <;> first | rfl | exact hid _ _ | simp_all [rel]

/-- The gauge transformation normalizing `system e` to `norm (parity e)`. -/
@[expose] def gauge (e : Edges) : P → Bool
  | a => false
  | b => e.ac ^^ e.bc
  | c => e.ac
  | d => e.ad

/-- Naturality equation for `gauge` on every comparable pair `x ≤ y`. -/
theorem gauge_eq (e : Edges) {x y : P} (h : x ≤ y) :
    (lab e x y ^^ gauge e y) = (gauge e x ^^ lab ⟨false, false, false, parity e⟩ x y) := by
  change rel x y at h
  rcases e with ⟨ac, ad, bc, bd⟩
  cases x <;> cases y <;> simp_all [rel, lab, gauge, parity]
  all_goals cases ac <;> cases ad <;> cases bc <;> cases bd <;> rfl

/-- Every element of `Bool` defines an isomorphism in the groupoid `B`. -/
@[expose] def isoBool {x y : B} (b : Bool) : x ≅ y where
  hom := b
  inv := b
  hom_inv_id := by cases b <;> rfl
  inv_hom_id := by cases b <;> rfl

/-- Every functor `F : P ⥤ B` is naturally isomorphic to the normal form `norm (parity (edges F))`. -/
@[expose] def normIso (F : P ⥤ B) : F ≅ norm (parity (edges F)) :=
  NatIso.ofComponents (fun x ↦ isoBool (gauge (edges F) x)) fun {x y} f ↦ by
    change (val (F.map f) ^^ gauge (edges F) y) =
      (gauge (edges F) x ^^ lab ⟨false, false, false, parity (edges F)⟩ x y)
    rw [map_lab]
    exact gauge_eq _ (leOfHom f)

/-- A natural transformation between normal forms forces their monodromy labels to agree. -/
theorem norm_hom_eq {s t : Bool} (f : norm s ⟶ norm t) : s = t := by
  let A := val (f.app a)
  let B' := val (f.app b)
  let C := val (f.app c)
  let D := val (f.app d)
  have hac := f.naturality (edge a c trivial)
  have had := f.naturality (edge a d trivial)
  have hbc := f.naturality (edge b c trivial)
  have hbd := f.naturality (edge b d trivial)
  change (false ^^ C) = (A ^^ false) at hac
  change (false ^^ D) = (A ^^ false) at had
  change (false ^^ C) = (B' ^^ false) at hbc
  change (s ^^ D) = (B' ^^ t) at hbd
  simp only [Bool.false_xor, Bool.xor_false] at hac had hbc
  rw [had, ← hbc, hac, Bool.xor_comm A t] at hbd
  exact Bool.xor_left_inj.mp hbd

/-- Any natural transformation `F ⟶ G` preserves square monodromy parity. -/
theorem parity_naturality {F G : P ⥤ B} (f : F ⟶ G) : parity (edges F) = parity (edges G) :=
  norm_hom_eq ((normIso F).inv ≫ f ≫ (normIso G).hom)

/-- Two functors `P ⥤ B` are naturally isomorphic if and only if they have the same square monodromy. -/
theorem iso_iff (F G : P ⥤ B) : Nonempty (F ≅ G) ↔ parity (edges F) = parity (edges G) := by
  constructor
  · rintro ⟨e⟩; exact parity_naturality e.hom
  · intro h
    exact ⟨normIso F ≪≫ eqToIso (congrArg norm h) ≪≫ (normIso G).symm⟩

/-- The connected component in `SSet.π₀ (nerve (P ⥤ B))` represented by a functor `F : P ⥤ B`. -/
@[expose] def component (F : P ⥤ B) : SSet.π₀ (nerve (P ⥤ B)) := SSet.π₀.mk (nerveEquiv.symm F)

/-- The connected components of `nerve (P ⥤ B)` are classified by square monodromy `Bool`. -/
@[expose] def components : SSet.π₀ (nerve (P ⥤ B)) ≃ Bool where
  toFun := SSet.π₀.lift (fun v ↦ parity (edges (nerveEquiv v)))
    fun {_ _} e ↦ parity_naturality (nerve.homEquiv e)
  invFun s := component (norm s)
  left_inv u := by
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨F, rfl⟩ := nerveEquiv.symm.surjective v
    exact (SSet.π₀.sound (nerve.edgeMk (normIso F).hom)).symm
  right_inv s := norm_parity s

/-! ### Homotopy classes of continuous maps versus functor-groupoid components -/

/-- Any two continuous maps from `P` to a path-connected `T₁` space are homotopic. -/
theorem all_homotopic {T : Type*} [TopologicalSpace T] [T1Space T] [PathConnectedSpace T]
    (f g : C(P, T)) : f.Homotopic g := by
  have he (h : C(P, T)) : h = ContinuousMap.const P (h a) :=
    ContinuousMap.ext (every_map_constant h.continuous)
  -- rewrite only the outer occurrences, preserving the endpoints of the chosen path
  exact (he f) ▸ (he g) ▸ ⟨(PathConnectedSpace.somePath (f a) (g a)).toHomotopyConst⟩

/-- For any path-connected `T₁` target `T`, the homotopy-class quotient of `C(P, T)` is a
subsingleton. -/
theorem homotopy_classes_subsingleton {T : Type*} [TopologicalSpace T] [T1Space T]
    [PathConnectedSpace T] : Subsingleton (Quot (@ContinuousMap.Homotopic P T _ _)) := by
  constructor
  rintro ⟨f⟩ ⟨g⟩
  exact Quot.sound (all_homotopic f g)

/-- No map from the topological homotopy-class quotient `Quot (@ContinuousMap.Homotopic P T _ _)`
(for any path-connected `T₁` space `T`) to `SSet.π₀ (nerve (P ⥤ B))` can be surjective. -/
theorem comparison_not_surjective {T : Type*} [TopologicalSpace T] [T1Space T]
    [PathConnectedSpace T]
    (comparison : Quot (@ContinuousMap.Homotopic P T _ _) → SSet.π₀ (nerve (P ⥤ B))) :
    ¬ Function.Surjective comparison := by
  intro H
  let : Subsingleton (Quot (@ContinuousMap.Homotopic P T _ _)) :=
    homotopy_classes_subsingleton
  have hbool : Subsingleton Bool := (components.surjective.comp H).subsingleton
  exact Bool.false_ne_true (hbool.elim false true)

/-! ### Local-data (sheaf / torsor) interpretation on the topology of `P` -/

/-- Compatible choices of sheets over a subset `U ⊆ P` for a local system `F : P ⥤ B`. -/
@[ext] structure Sections (F : P ⥤ B) (U : Set P) where
  atPoint : U → Bool
  along {x y : P} (hx : x ∈ U) (hy : y ∈ U) (f : x ⟶ y) :
    atPoint ⟨y, hy⟩ = (atPoint ⟨x, hx⟩ ^^ val (F.map f))

/-- Restriction of compatible sheet families along an inclusion `V ⊆ U`. -/
@[expose] def restrict {F : P ⥤ B} {U V : Set P} (h : V ⊆ U) (s : Sections F U) :
    Sections F V where
  atPoint x := s.atPoint ⟨x, h x.2⟩
  along hx hy f := s.along (h hx) (h hy) f

/-- Compatible sections on any open cover glue uniquely to a section on the union. -/
theorem unique_gluing {F : P ⥤ B} {ι : Type*} (U : ι → Set P) (ho : ∀ i, IsOpen (U i))
    (s : ∀ i, Sections F (U i))
    (compat : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      (s i).atPoint ⟨x, hi⟩ = (s j).atPoint ⟨x, hj⟩) :
    ∃! t : Sections F (⋃ i, U i), ∀ i, restrict (subset_iUnion U i) t = s i := by
  classical
  let idx (x : ↥(⋃ i, U i)) := (mem_iUnion.mp x.2).choose
  have belongs (x : ↥(⋃ i, U i)) : x.val ∈ U (idx x) := (mem_iUnion.mp x.2).choose_spec
  let v (x : ↥(⋃ i, U i)) := (s (idx x)).atPoint ⟨x, belongs x⟩
  have hv (x : ↥(⋃ i, U i)) (i : ι) (hi : x.val ∈ U i) :
      v x = (s i).atPoint ⟨x, hi⟩ := compat _ _ _ _ _
  let t : Sections F (⋃ i, U i) := {
    atPoint := v
    along := fun {x y} hx hy f ↦ by
      let i := idx ⟨x, hx⟩
      have xi : x ∈ U i := belongs ⟨x, hx⟩
      have yi : y ∈ U i := ho i (leOfHom f) xi
      rw [hv ⟨y, hy⟩ i yi, hv ⟨x, hx⟩ i xi]
      exact (s i).along xi yi f }
  refine ⟨t, fun i ↦ Sections.ext (funext fun x ↦ hv _ i x.2), ?_⟩
  intro t' ht
  apply Sections.ext; funext x
  let i := idx x
  exact congrArg (fun u : Sections F (U i) ↦ u.atPoint ⟨x, belongs x⟩) (ht i)

/-- Restriction along the identity inclusion is the identity. -/
theorem restrict_refl {F : P ⥤ B} {U : Set P} (s : Sections F U) :
    restrict (Subset.rfl : U ⊆ U) s = s := rfl

/-- Restriction is strictly functorial with respect to subset inclusions. -/
theorem restrict_comp {F : P ⥤ B} {U V W : Set P} (h : V ⊆ U) (k : W ⊆ V) (s : Sections F U) :
    restrict k (restrict h s) = restrict (k.trans h) s := rfl

/-- The two principal opens `Ici a` and `Ici b` cover `P`. -/
theorem two_chart_cover : Ici a ∪ Ici b = (univ : Set P) := by
  ext x; change (rel a x ∨ rel b x) ↔ True; cases x <;> simp [rel]

/-- The overlap of the two principal charts `Ici a` and `Ici b` consists of the two maximal points
`c` and `d`. -/
theorem chart_overlap : Ici a ∩ Ici b = ({c, d} : Set P) := by
  ext x; change (rel a x ∧ rel b x) ↔ (x = c ∨ x = d); cases x <;> simp [rel]

/-- Over every principal open `Ici x`, evaluation at `x` identifies sections of `F` with `Bool`. -/
@[expose] def localTrivial (F : P ⥤ B) (x : P) : Sections F (Ici x) ≃ Bool where
  toFun s := s.atPoint ⟨x, le_refl x⟩
  invFun u := {
    atPoint := fun y ↦ u ^^ val (F.map (homOfLE y.2))
    along := fun {y z} hy hz f ↦ by
      have c : homOfLE hz = homOfLE hy ≫ f := Subsingleton.elim _ _
      rw [c, F.map_comp]
      change (u ^^ (val (F.map _) ^^ val (F.map f))) = ((u ^^ val (F.map _)) ^^ val (F.map f))
      exact (Bool.xor_assoc ..).symm }
  left_inv s := Sections.ext (funext fun y ↦ (s.along (le_refl x : x ≤ x) y.2 (homOfLE y.2)).symm)
  right_inv u := by
    change (u ^^ val (F.map (𝟙 x))) = u
    rw [F.map_id]
    exact Bool.xor_false u

/-- A global section of `F` determines a natural transformation `norm false ⟶ F`. -/
@[expose] def globalToHom {F : P ⥤ B} (s : Sections F univ) : norm false ⟶ F where
  app x := s.atPoint ⟨x, trivial⟩
  naturality {x y} f := by
    have h : val ((norm false).map f) = false := by cases x <;> cases y <;> rfl
    change (val ((norm false).map f) ^^ s.atPoint ⟨y, trivial⟩) =
      (s.atPoint ⟨x, trivial⟩ ^^ val (F.map f))
    rw [h, Bool.false_xor]
    exact s.along trivial trivial f

/-- The twisted local system `norm true` admits no global section. -/
theorem twisted_no_global : IsEmpty (Sections (norm true) univ) :=
  ⟨fun s ↦ Bool.false_ne_true (norm_hom_eq (globalToHom s))⟩

/-- The constant global section of the untwisted system `norm false` with value `u : Bool`. -/
@[expose] def untwisted_global (u : Bool) : Sections (norm false) univ where
  atPoint _ := u
  along {x y} _ _ f := by cases x <;> cases y <;> exact (Bool.xor_false u).symm

/-- Every principal open `Ici x` supports two distinct sections of `F`. -/
theorem principal_sheets_distinct (F : P ⥤ B) (x : P) :
    (localTrivial F x).symm false ≠ (localTrivial F x).symm true :=
  fun h ↦ Bool.false_ne_true ((localTrivial F x).symm.injective h)

/-- On every subset of a principal open `Ici x`, transport from `x` trivializes the torsor
`Sections F V` onto `Sections (norm false) V`. This is natural under further restriction
(`chart_natural`). -/
@[expose] def chart {F : P ⥤ B} {x : P} {V : Set P} (hx : V ⊆ Ici x) :
    Sections F V ≃ Sections (norm false) V := by
  let g (z : V) := val (F.map (homOfLE (hx z.2)))
  have gmove {y z : P} (hy : y ∈ V) (hz : z ∈ V) (f : y ⟶ z) :
      g ⟨z, hz⟩ = (g ⟨y, hy⟩ ^^ val (F.map f)) := by
    have e : homOfLE (hx hz) = homOfLE (hx hy) ≫ f := Subsingleton.elim _ _
    dsimp [g]
    rw [e, F.map_comp]; rfl
  have nmove {y z : P} (f : y ⟶ z) : val ((norm false).map f) = false := by
    cases y <;> cases z <;> rfl
  have cancel (r q t : Bool) : ((r ^^ t) ^^ (q ^^ t)) = (r ^^ q) := by
    rw [← Bool.xor_assoc, Bool.xor_right_comm r t q, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  have assoc' (r q t : Bool) : (r ^^ (q ^^ t)) = ((r ^^ q) ^^ t) := (Bool.xor_assoc ..).symm
  have cancelSelf (r t : Bool) : ((r ^^ t) ^^ t) = r := by
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  exact {
    toFun := fun s ↦ {
      atPoint := fun z ↦ s.atPoint z ^^ g z
      along := fun hy hz f ↦ by
        rw [s.along hy hz f, gmove hy hz f, nmove f, Bool.xor_false]
        exact cancel .. }
    invFun := fun s ↦ {
      atPoint := fun z ↦ s.atPoint z ^^ g z
      along := fun hy hz f ↦ by
        rw [s.along hy hz f, gmove hy hz f, nmove f, Bool.xor_false]
        exact assoc' .. }
    left_inv := fun s ↦ Sections.ext (funext fun z ↦ cancelSelf (s.atPoint z) (g z))
    right_inv := fun s ↦ Sections.ext (funext fun z ↦ cancelSelf (s.atPoint z) (g z)) }

/-- The principal-chart trivialization commutes with restriction along `W ⊆ V ⊆ Ici x`. -/
theorem chart_natural {F : P ⥤ B} {x : P} {W V : Set P} (hv : V ⊆ Ici x) (hw : W ⊆ V)
    (s : Sections F V) : restrict hw (chart hv s) = chart (hw.trans hv) (restrict hw s) := rfl

end HigherToposTheory.AlexandrovCrown
