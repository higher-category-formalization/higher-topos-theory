module

public import HigherToposTheory.Chapter1.GeometricKanLifting
public import HigherToposTheory.Chapter1.RealizedPrism
public import HigherToposTheory.Chapter1.RealizedSimplexBoundary
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import Mathlib.CategoryTheory.Sites.Grothendieck

import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Topological and simplicial local lifting characterizations

Defines the literal class of local equivalences from
[HTT Proposition 6.5.2.1(W)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=683)
(April 9, 2017, printed pp. 665–666) for simplicial presheaves on a small Grothendieck site
`(C, J)`, and proves the single-space equivalences relating:

1. topological relative lifting against `∂𝔻 n ↪ 𝔻 n` (and equivalently `|∂Δ[n]| ↪ |Δ[n]|`),
2. simplicial relative lifting against `∂Δ[n] ↪ Δ[n]` in `TopCat.toSSet.obj |−|`,
3. strict simplicial lifting along any `(anodyne, Kan fibration)` factorization, and
4. invariance under pointwise geometric weak equivalences and square homotopies.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory CartesianMonoidalCategory
  MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial TopCat Topology unitInterval SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

/-! ### Section 1: Single-space topological and simplicial lifting predicates -/

/-- The single-space topological lifting condition of HTT Proposition 6.5.2.1(W):
a dotted arrow `l : 𝔻 n ⟶ X` making the upper triangle commute strictly and the lower triangle
commute up to a homotopy fixed on `∂𝔻 n`. -/
@[expose] def HasTopologicalDiskRelLift {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (u : (∂𝔻 n : TopCat.{u}) ⟶ X) (v : (𝔻 n : TopCat.{u}) ⟶ Y) : Prop :=
  ∃ l : (𝔻 n : TopCat.{u}) ⟶ X,
    TopCat.diskBoundaryInclusion n ≫ l = u ∧
      (l ≫ f).hom.HomotopicRel v.hom (Set.range (TopCat.diskBoundaryInclusion n))

/-- The same single-space topological lifting condition phrased for the realized simplicial
boundary `|∂Δ[n]| ⟶ |Δ[n]|`. -/
@[expose] def HasTopologicalSimplexRelLift {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (u : |(∂Δ[n] : SSet.{u})| ⟶ X) (v : |(Δ[n] : SSet.{u})| ⟶ Y) : Prop :=
  ∃ l : |(Δ[n] : SSet.{u})| ⟶ X,
    toTop.map (SSet.boundary n).ι ≫ l = u ∧
      (l ≫ f).hom.HomotopicRel v.hom (Set.range (toTop.map (SSet.boundary n).ι))

/-- Postcomposing a topological disk lift along a commutative square preserves the lifting
witness. -/
theorem HasTopologicalDiskRelLift.postcomp {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f') {n : ℕ}
    {u : (∂𝔻 n : TopCat.{u}) ⟶ X} {v : (𝔻 n : TopCat.{u}) ⟶ Y}
    (h : HasTopologicalDiskRelLift f u v) :
    HasTopologicalDiskRelLift f' (u ≫ a) (v ≫ b) := by
  obtain ⟨l, hl, ⟨H⟩⟩ := h
  refine ⟨l ≫ a, by rw [← Category.assoc, hl], ⟨?_⟩⟩
  refine
    { toContinuousMap := b.hom.comp H.toContinuousMap
      map_zero_left := fun x ↦ by
        have h0 : H (0, x) = (l ≫ f).hom x := H.apply_zero x
        change b.hom (H (0, x)) = (l ≫ a ≫ f').hom x
        rw [h0]
        change (l ≫ f ≫ b).hom x = (l ≫ a ≫ f').hom x
        rw [w]
      map_one_left := fun x ↦ by
        have h1 : H (1, x) = v.hom x := H.apply_one x
        change b.hom (H (1, x)) = (v ≫ b).hom x
        rw [h1]
        rfl
      prop' := fun t x hx ↦ by
        have hp : H (t, x) = (l ≫ f).hom x := H.prop' t x hx
        change b.hom (H (t, x)) = (l ≫ a ≫ f').hom x
        rw [hp]
        change (l ≫ f ≫ b).hom x = (l ≫ a ≫ f').hom x
        rw [w] }

/-- Postcomposing a realized-simplex lift along a commutative square preserves the lifting
witness. -/
theorem HasTopologicalSimplexRelLift.postcomp {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f') {n : ℕ}
    {u : |(∂Δ[n] : SSet.{u})| ⟶ X} {v : |(Δ[n] : SSet.{u})| ⟶ Y}
    (h : HasTopologicalSimplexRelLift f u v) :
    HasTopologicalSimplexRelLift f' (u ≫ a) (v ≫ b) := by
  obtain ⟨l, hl, ⟨H⟩⟩ := h
  refine ⟨l ≫ a, by rw [← Category.assoc, hl], ⟨?_⟩⟩
  refine
    { toContinuousMap := b.hom.comp H.toContinuousMap
      map_zero_left := fun x ↦ by
        have h0 : H (0, x) = (l ≫ f).hom x := H.apply_zero x
        change b.hom (H (0, x)) = (l ≫ a ≫ f').hom x
        rw [h0]
        change (l ≫ f ≫ b).hom x = (l ≫ a ≫ f').hom x
        rw [w]
      map_one_left := fun x ↦ by
        have h1 : H (1, x) = v.hom x := H.apply_one x
        change b.hom (H (1, x)) = (v ≫ b).hom x
        rw [h1]
        rfl
      prop' := fun t x hx ↦ by
        have hp : H (t, x) = (l ≫ f).hom x := H.prop' t x hx
        change b.hom (H (t, x)) = (l ≫ a ≫ f').hom x
        rw [hp]
        change (l ≫ f ≫ b).hom x = (l ≫ a ≫ f').hom x
        rw [w] }

/-- Transporting along `RealizedSimplex.boundaryArrowIso n` identifies the disk and realized
simplicial boundary lifting conditions. -/
theorem hasTopologicalDiskRelLift_iff_simplex {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (u : (∂𝔻 n : TopCat.{u}) ⟶ X) (v : (𝔻 n : TopCat.{u}) ⟶ Y) :
    HasTopologicalDiskRelLift f u v ↔
      HasTopologicalSimplexRelLift f
        ((TopCat.isoOfHomeo (RealizedSimplex.sphereHomeo n)).hom ≫ u)
        ((TopCat.isoOfHomeo (RealizedSimplex.diskHomeo n)).hom ≫ v) := by
  let eS := TopCat.isoOfHomeo (RealizedSimplex.sphereHomeo.{u} n)
  let eD := TopCat.isoOfHomeo (RealizedSimplex.diskHomeo.{u} n)
  have hsq : toTop.map (SSet.boundary.{u} n).ι ≫ eD.hom =
      eS.hom ≫ TopCat.diskBoundaryInclusion n := RealizedSimplex.boundary_disk_square n
  have hsq_inv : TopCat.diskBoundaryInclusion n ≫ eD.inv =
      eS.inv ≫ toTop.map (SSet.boundary.{u} n).ι := by
    rw [Iso.comp_inv_eq, Category.assoc]
    have h1 : eS.inv ≫ toTop.map (SSet.boundary.{u} n).ι ≫ eD.hom =
        TopCat.diskBoundaryInclusion n := by
      rw [hsq, Iso.inv_hom_id_assoc]
    exact h1.symm
  constructor
  · rintro ⟨l, hl, ⟨H⟩⟩
    refine ⟨eD.hom ≫ l, by rw [← Category.assoc, hsq, Category.assoc, hl], ⟨?_⟩⟩
    refine
      { toContinuousMap := H.toContinuousMap.comp ((ContinuousMap.id I).prodMap eD.hom.hom)
        map_zero_left := fun x ↦ H.apply_zero (eD.hom x)
        map_one_left := fun x ↦ H.apply_one (eD.hom x)
        prop' := fun t x hx ↦ by
          rcases hx with ⟨z, rfl⟩
          have hmem : eD.hom (toTop.map (SSet.boundary n).ι z) ∈
              Set.range (TopCat.diskBoundaryInclusion n) :=
            ⟨eS.hom z, (ConcreteCategory.congr_hom hsq z).symm⟩
          exact H.prop' t (eD.hom (toTop.map (SSet.boundary n).ι z)) hmem }
  · rintro ⟨l, hl, ⟨H⟩⟩
    refine ⟨eD.inv ≫ l, ?_, ⟨?_⟩⟩
    · rw [← Category.assoc, hsq_inv, Category.assoc, hl, Iso.inv_hom_id_assoc]
    · refine
        { toContinuousMap := H.toContinuousMap.comp ((ContinuousMap.id I).prodMap eD.inv.hom)
          map_zero_left := fun x ↦ H.apply_zero (eD.inv x)
          map_one_left := fun x ↦ by
            change H (1, eD.inv x) = v x
            rw [H.apply_one]
            exact congrArg v (ConcreteCategory.congr_hom eD.inv_hom_id x)
          prop' := fun t x hx ↦ by
            rcases hx with ⟨z, rfl⟩
            have hmem : eD.inv (TopCat.diskBoundaryInclusion n z) ∈
                Set.range (toTop.map (SSet.boundary n).ι) :=
              ⟨eS.inv z, (ConcreteCategory.congr_hom hsq_inv z).symm⟩
            exact H.prop' t (eD.inv (TopCat.diskBoundaryInclusion n z)) hmem }

/-! ### Section 2: Literal HTT Proposition 6.5.2.1(W) local equivalences -/

section PresheafDefinitions

variable {C : Type u} [SmallCategory C]

/-- **HTT Proposition 6.5.2.1(W)** (April 9, 2017, PDF pp. 683–684, printed pp. 665–666):
a morphism `f : F ⟶ G` of simplicial presheaves on `(C, J)` is a *local equivalence* if for every
object `c : C`, every `n : ℕ`, and every commutative square from `∂𝔻 n ↪ 𝔻 n` into
`|F(c)| ⟶ |G(c)|`, there exists a family of morphisms generating a `J`-covering sieve on `c`
on which the induced square admits a dotted lift making the upper triangle commute strictly and
the lower triangle commute up to a homotopy fixed on `∂𝔻 n`. -/
@[expose] def IsLocalEquivalence (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ G) : Prop :=
  ∀ (c : C) (n : ℕ) (u : (∂𝔻 n : TopCat.{u}) ⟶ |F.obj (op c)|)
    (v : (𝔻 n : TopCat.{u}) ⟶ |G.obj (op c)|),
    TopCat.diskBoundaryInclusion n ≫ v = u ≫ toTop.map (f.app (op c)) →
    ∃ R : Presieve c, Sieve.generate R ∈ J c ∧
      ∀ ⦃d : C⦄ (g : d ⟶ c), R g →
        HasTopologicalDiskRelLift (toTop.map (f.app (op d)))
          (u ≫ toTop.map (F.map g.op)) (v ≫ toTop.map (G.map g.op))

/-- The class `(W)` of local equivalences of HTT Proposition 6.5.2.1 as a `MorphismProperty`. -/
@[expose] def localEquivalences (J : GrothendieckTopology C) :
    MorphismProperty (Cᵒᵖ ⥤ SSet.{u}) :=
  fun _ _ f ↦ IsLocalEquivalence J f

/-- The sieve of morphisms `g : d ⟶ c` over which a given disk lifting problem admits a
topological relative lift. -/
@[expose] def diskRelLiftSieve {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) {c : C} {n : ℕ}
    (u : (∂𝔻 n : TopCat.{u}) ⟶ |F.obj (op c)|) (v : (𝔻 n : TopCat.{u}) ⟶ |G.obj (op c)|) :
    Sieve c where
  arrows d g := HasTopologicalDiskRelLift (toTop.map (f.app (op d)))
    (u ≫ toTop.map (F.map g.op)) (v ≫ toTop.map (G.map g.op))
  downward_closed {d e} {g} hg h := by
    have hnat : toTop.map (f.app (op d)) ≫ toTop.map (G.map h.op) =
        toTop.map (F.map h.op) ≫ toTop.map (f.app (op e)) := by
      rw [← toTop.map_comp, ← toTop.map_comp, f.naturality h.op]
    have h' := hg.postcomp hnat
    simpa only [op_comp, Functor.map_comp, Category.assoc] using h'

/-- The sieve of morphisms `g : d ⟶ c` over which a given realized-simplex lifting problem
admits a topological relative lift. -/
@[expose] def simplexRelLiftSieve {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) {c : C} {n : ℕ}
    (u : |(∂Δ[n] : SSet.{u})| ⟶ |F.obj (op c)|) (v : |(Δ[n] : SSet.{u})| ⟶ |G.obj (op c)|) :
    Sieve c where
  arrows d g := HasTopologicalSimplexRelLift (toTop.map (f.app (op d)))
    (u ≫ toTop.map (F.map g.op)) (v ≫ toTop.map (G.map g.op))
  downward_closed {d e} {g} hg h := by
    have hnat : toTop.map (f.app (op d)) ≫ toTop.map (G.map h.op) =
        toTop.map (F.map h.op) ≫ toTop.map (f.app (op e)) := by
      rw [← toTop.map_comp, ← toTop.map_comp, f.naturality h.op]
    have h' := hg.postcomp hnat
    simpa only [op_comp, Functor.map_comp, Category.assoc] using h'

/-- A morphism is a local equivalence iff the sieve of topological disk lifts is covering for
every commutative square. -/
theorem isLocalEquivalence_iff_sieve (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ G) :
    IsLocalEquivalence J f ↔
      ∀ (c : C) (n : ℕ) (u : (∂𝔻 n : TopCat.{u}) ⟶ |F.obj (op c)|)
        (v : (𝔻 n : TopCat.{u}) ⟶ |G.obj (op c)|),
        TopCat.diskBoundaryInclusion n ≫ v = u ≫ toTop.map (f.app (op c)) →
        diskRelLiftSieve f u v ∈ J c := by
  constructor
  · intro hf c n u v sq
    obtain ⟨R, hR, hlift⟩ := hf c n u v sq
    refine J.superset_covering ?_ hR
    rintro d g ⟨e, h, k, hk, rfl⟩
    exact (diskRelLiftSieve f u v).downward_closed (hlift k hk) h
  · intro hf c n u v sq
    exact ⟨(diskRelLiftSieve f u v).arrows,
      by simpa [Sieve.generate_sieve] using hf c n u v sq, fun _ _ h ↦ h⟩

/-- Equivalently, a morphism is a local equivalence iff the sieve of realized-simplex relative
lifts is covering for every commutative square from `|∂Δ[n]| ↪ |Δ[n]|`. -/
theorem isLocalEquivalence_iff_simplex_sieve (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ G) :
    IsLocalEquivalence J f ↔
      ∀ (c : C) (n : ℕ) (u : |(∂Δ[n] : SSet.{u})| ⟶ |F.obj (op c)|)
        (v : |(Δ[n] : SSet.{u})| ⟶ |G.obj (op c)|),
        toTop.map (SSet.boundary n).ι ≫ v = u ≫ toTop.map (f.app (op c)) →
        simplexRelLiftSieve f u v ∈ J c := by
  rw [isLocalEquivalence_iff_sieve]
  constructor
  · intro hf c n u v sq
    let eS := TopCat.isoOfHomeo (RealizedSimplex.sphereHomeo.{u} n)
    let eD := TopCat.isoOfHomeo (RealizedSimplex.diskHomeo.{u} n)
    have hsq_inv : TopCat.diskBoundaryInclusion n ≫ eD.inv =
        eS.inv ≫ toTop.map (SSet.boundary.{u} n).ι := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have h1 : eS.inv ≫ toTop.map (SSet.boundary.{u} n).ι ≫ eD.hom =
          TopCat.diskBoundaryInclusion n := by
        rw [RealizedSimplex.boundary_disk_square n, Iso.inv_hom_id_assoc]
      exact h1.symm
    have hcomm : TopCat.diskBoundaryInclusion n ≫ (eD.inv ≫ v) =
        (eS.inv ≫ u) ≫ toTop.map (f.app (op c)) := by
      rw [← Category.assoc, hsq_inv, Category.assoc, sq, Category.assoc]
    have hmem := hf c n (eS.inv ≫ u) (eD.inv ≫ v) hcomm
    have heq : diskRelLiftSieve f (eS.inv ≫ u) (eD.inv ≫ v) = simplexRelLiftSieve f u v := by
      ext d g
      change HasTopologicalDiskRelLift _ _ _ ↔ HasTopologicalSimplexRelLift _ _ _
      rw [hasTopologicalDiskRelLift_iff_simplex]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, eS, eD]
    rwa [heq] at hmem
  · intro hf c n u v sq
    let eS := TopCat.isoOfHomeo (RealizedSimplex.sphereHomeo.{u} n)
    let eD := TopCat.isoOfHomeo (RealizedSimplex.diskHomeo.{u} n)
    have hcomm : toTop.map (SSet.boundary n).ι ≫ (eD.hom ≫ v) =
        (eS.hom ≫ u) ≫ toTop.map (f.app (op c)) := by
      rw [← Category.assoc, RealizedSimplex.boundary_disk_square n, Category.assoc, sq,
        Category.assoc]
    have hmem := hf c n (eS.hom ≫ u) (eD.hom ≫ v) hcomm
    have heq : diskRelLiftSieve f u v = simplexRelLiftSieve f (eS.hom ≫ u) (eD.hom ≫ v) := by
      ext d g
      change HasTopologicalDiskRelLift _ _ _ ↔ HasTopologicalSimplexRelLift _ _ _
      rw [hasTopologicalDiskRelLift_iff_simplex]
      simp only [Category.assoc, eS, eD]
    rwa [heq]

/-- Strict simplicial lifting witness for a single boundary square. -/
@[expose] def HasStrictLift {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (u : (∂Δ[n] : SSet.{u}) ⟶ X) (v : (Δ[n] : SSet.{u}) ⟶ Y) : Prop :=
  ∃ l : (Δ[n] : SSet.{u}) ⟶ X, (SSet.boundary n).ι ≫ l = u ∧ l ≫ f = v

/-- The sieve of morphisms `g : d ⟶ c` over which a simplicial boundary square admits a strict
lift. -/
@[expose] def strictLiftSieve {E D : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D) {c : C} {n : ℕ}
    (u : (∂Δ[n] : SSet.{u}) ⟶ E.obj (op c)) (v : (Δ[n] : SSet.{u}) ⟶ D.obj (op c)) :
    Sieve c where
  arrows d g := HasStrictLift (p.app (op d)) (u ≫ E.map g.op) (v ≫ D.map g.op)
  downward_closed {d e} {g} hg h := by
    obtain ⟨l, hl₁, hl₂⟩ := hg
    refine ⟨l ≫ E.map h.op, ?_, ?_⟩
    · rw [← Category.assoc, hl₁, Category.assoc, ← E.map_comp]; rfl
    · rw [Category.assoc, p.naturality h.op, ← Category.assoc, hl₂, Category.assoc, ← D.map_comp]
      rfl

/-- Local strict simplicial boundary lifting (local trivial fibration) for a morphism of
simplicial presheaves on `(C, J)`. -/
@[expose] def HasLocalSimplicialLifts (J : GrothendieckTopology C) {E D : Cᵒᵖ ⥤ SSet.{u}}
    (p : E ⟶ D) : Prop :=
  ∀ (c : C) (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ E.obj (op c))
    (v : (Δ[n] : SSet.{u}) ⟶ D.obj (op c)),
    (SSet.boundary n).ι ≫ v = u ≫ p.app (op c) → strictLiftSieve p u v ∈ J c

end PresheafDefinitions

/-! ### Section 3: Simplicial relative lifting and the `|−| ⊣ Sing` adjunction -/

/-- Single-space simplicial lifting up to a prism homotopy fixed on `∂Δ[n]`. -/
@[expose] def HasSimplicialRelLift {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (u : (∂Δ[n] : SSet.{u}) ⟶ X) (v : (Δ[n] : SSet.{u}) ⟶ Y) : Prop :=
  ∃ (l : (Δ[n] : SSet.{u}) ⟶ X) (H : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ Y),
    (SSet.boundary n).ι ≫ l = u ∧
    RealizedPrism.face (Δ[n] : SSet.{u}) false ≫ H = l ≫ f ∧
    RealizedPrism.face (Δ[n] : SSet.{u}) true ≫ H = v ∧
    ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫ H =
      snd (Δ[1] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≫ (u ≫ f)

/-- A strict simplicial lift is a fortiori a simplicial relative lift (via the constant
homotopy). -/
theorem HasStrictLift.toSimplicialRelLift {X Y : SSet.{u}} {f : X ⟶ Y} {n : ℕ}
    {u : (∂Δ[n] : SSet.{u}) ⟶ X} {v : (Δ[n] : SSet.{u}) ⟶ Y} (h : HasStrictLift f u v) :
    HasSimplicialRelLift f u v := by
  obtain ⟨l, hl₁, hl₂⟩ := h
  refine ⟨l, snd (Δ[1] : SSet.{u}) Δ[n] ≫ v, hl₁, ?_, ?_, ?_⟩
  · rw [RealizedPrism.face_snd_assoc, hl₂]
  · rw [RealizedPrism.face_snd_assoc]
  · rw [whiskerLeft_snd_assoc, ← hl₂, ← Category.assoc (SSet.boundary n).ι, hl₁]

/-- Topological relative lifting along `f : X ⟶ Y` in `TopCat.{u}` is equivalent to simplicial
relative lifting of the adjoint square along `TopCat.toSSet.map f`. -/
theorem hasTopologicalSimplexRelLift_iff_simplicialRelLift {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (u : |(∂Δ[n] : SSet.{u})| ⟶ X) (v : |(Δ[n] : SSet.{u})| ⟶ Y) :
    HasTopologicalSimplexRelLift f u v ↔
      HasSimplicialRelLift (TopCat.toSSet.map f)
        (sSetTopAdj.homEquiv _ _ u) (sSetTopAdj.homEquiv _ _ v) := by
  constructor
  · rintro ⟨l, hl, ⟨H⟩⟩
    let k : |(Δ[1] : SSet.{u}) ⊗ Δ[n]| ⟶ Y :=
      TopCat.ofHom (H.toContinuousMap.comp (RealizedPrism.homeo (Δ[n] : SSet.{u})))
    refine ⟨sSetTopAdj.homEquiv _ _ l, sSetTopAdj.homEquiv _ _ k, ?_, ?_, ?_, ?_⟩
    · rw [← sSetTopAdj.homEquiv_naturality_left, hl]
    · rw [← sSetTopAdj.homEquiv_naturality_left, ← sSetTopAdj.homEquiv_naturality_right]
      apply congrArg (sSetTopAdj.homEquiv _ _)
      apply TopCat.ext
      intro x
      change H (RealizedPrism.homeo Δ[n] (toTop.map (RealizedPrism.face Δ[n] false) x)) = _
      rw [RealizedPrism.homeo_face]
      exact H.apply_zero x
    · rw [← sSetTopAdj.homEquiv_naturality_left]
      apply congrArg (sSetTopAdj.homEquiv _ _)
      apply TopCat.ext
      intro x
      change H (RealizedPrism.homeo Δ[n] (toTop.map (RealizedPrism.face Δ[n] true) x)) = _
      rw [RealizedPrism.homeo_face]
      exact H.apply_one x
    · rw [← sSetTopAdj.homEquiv_naturality_right, ← sSetTopAdj.homEquiv_naturality_left,
        ← sSetTopAdj.homEquiv_naturality_left]
      apply congrArg (sSetTopAdj.homEquiv _ _)
      apply TopCat.ext
      intro z
      change H (RealizedPrism.homeo Δ[n]
          (toTop.map ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) z)) =
        (u ≫ f) (toTop.map (snd (Δ[1] : SSet.{u}) ∂Δ[n]) z)
      rw [show ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) =
          𝟙 (Δ[1] : SSet.{u}) ⊗ₘ (SSet.boundary n).ι from (MonoidalCategory.id_tensorHom _ _).symm,
        RealizedPrism.homeo_naturality, ← RealizedPrism.homeo_snd]
      have hprop := H.prop' (RealizedPrism.homeo ∂Δ[n] z).1
        (toTop.map (SSet.boundary n).ι (RealizedPrism.homeo ∂Δ[n] z).2) ⟨_, rfl⟩
      refine hprop.trans ?_
      change (toTop.map (SSet.boundary n).ι ≫ l ≫ f) (RealizedPrism.homeo ∂Δ[n] z).2 = _
      rw [← Category.assoc, hl]
  · rintro ⟨l, H, hl, h0, h1, hside⟩
    let l' : |(Δ[n] : SSet.{u})| ⟶ X := (sSetTopAdj.homEquiv _ _).symm l
    let H' : |(Δ[1] : SSet.{u}) ⊗ Δ[n]| ⟶ Y := (sSetTopAdj.homEquiv _ _).symm H
    have hl' : toTop.map (SSet.boundary n).ι ≫ l' = u := by
      apply (sSetTopAdj.homEquiv _ _).injective
      rw [sSetTopAdj.homEquiv_naturality_left, Equiv.apply_symm_apply, hl]
    have h0' : toTop.map (RealizedPrism.face Δ[n] false) ≫ H' = l' ≫ f := by
      apply (sSetTopAdj.homEquiv _ _).injective
      rw [sSetTopAdj.homEquiv_naturality_left, sSetTopAdj.homEquiv_naturality_right,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, h0]
    have h1' : toTop.map (RealizedPrism.face Δ[n] true) ≫ H' = v := by
      apply (sSetTopAdj.homEquiv _ _).injective
      rw [sSetTopAdj.homEquiv_naturality_left, Equiv.apply_symm_apply, h1]
    have hside' : toTop.map ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫ H' =
        toTop.map (snd (Δ[1] : SSet.{u}) ∂Δ[n]) ≫ u ≫ f := by
      apply (sSetTopAdj.homEquiv _ _).injective
      rw [sSetTopAdj.homEquiv_naturality_left, sSetTopAdj.homEquiv_naturality_left,
        sSetTopAdj.homEquiv_naturality_right, Equiv.apply_symm_apply, hside]
    refine ⟨l', hl', ⟨?_⟩⟩
    refine
      { toContinuousMap := H'.hom.comp (RealizedPrism.homeo (Δ[n] : SSet.{u})).symm
        map_zero_left := fun x ↦ by
          change H' ((RealizedPrism.homeo Δ[n]).symm (RealizedPrism.endpoint false, x)) = _
          rw [← RealizedPrism.homeo_face false x, Homeomorph.symm_apply_apply]
          exact ConcreteCategory.congr_hom h0' x
        map_one_left := fun x ↦ by
          change H' ((RealizedPrism.homeo Δ[n]).symm (RealizedPrism.endpoint true, x)) = _
          rw [← RealizedPrism.homeo_face true x, Homeomorph.symm_apply_apply]
          exact ConcreteCategory.congr_hom h1' x
        prop' := fun t x hx ↦ by
          rcases hx with ⟨y, rfl⟩
          let z : |(Δ[1] : SSet.{u}) ⊗ ∂Δ[n]| := (RealizedPrism.homeo ∂Δ[n]).symm (t, y)
          have hz : RealizedPrism.homeo ∂Δ[n] z = (t, y) := Homeomorph.apply_symm_apply _ _
          have hpair : (RealizedPrism.homeo Δ[n]).symm (t, toTop.map (SSet.boundary n).ι y) =
              toTop.map (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ (SSet.boundary n).ι) z := by
            apply (RealizedPrism.homeo Δ[n]).injective
            rw [Homeomorph.apply_symm_apply, RealizedPrism.homeo_naturality, hz]
          change H' ((RealizedPrism.homeo Δ[n]).symm (t, toTop.map (SSet.boundary n).ι y)) = _
          rw [hpair]
          have hs := ConcreteCategory.congr_hom hside' z
          change H' (toTop.map ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) z) =
            (u ≫ f) (toTop.map (snd (Δ[1] : SSet.{u}) ∂Δ[n]) z) at hs
          rw [show (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ (SSet.boundary n).ι) =
              (Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι from MonoidalCategory.id_tensorHom _ _,
            hs, ← RealizedPrism.homeo_snd, hz]
          change (u ≫ f) y = (toTop.map (SSet.boundary n).ι ≫ l' ≫ f) y
          rw [← Category.assoc, hl'] }

/-! ### Section 4: Reduction to strict lifts along Kan fibrations -/

/-- Both endpoint inclusions `Δ[0] ⟶ Δ[1]` are anodyne extensions. -/
theorem anodyneExtensions_endpointInclusion (right : Bool) :
    anodyneExtensions (RealizedPrism.endpointInclusion.{u} right) := by
  have hmono : Mono (RealizedPrism.endpointInclusion.{u} right) := by
    have hsec : RealizedPrism.endpointInclusion.{u} right ≫
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact mono_of_mono_fac hsec
  exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
    ⟨hmono, simplicialGeometricWeakEquivalences_stdSimplex _⟩

private theorem endpointInclusion_whiskerRight_eq_face (T : SSet.{u}) (right : Bool) :
    RealizedPrism.endpointInclusion.{u} right ▷ T =
      snd (Δ[0] : SSet.{u}) T ≫ RealizedPrism.face T right := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  rintro ⟨a, x⟩
  have hf : (RealizedPrism.face T right).app m x = (RealizedPrism.endpointSimplex right m, x) :=
    RealizedPrism.face_app right m x
  change ((RealizedPrism.endpointInclusion right).app m a, x) = (RealizedPrism.face T right).app m x
  rw [hf]
  refine Prod.ext ?_ rfl
  cases right
  · change (stdSimplex.δ (n := 0) 1).app m a = RealizedPrism.endpointSimplex false m
    rw [stdSimplex.δ_one_eq_const]
    apply stdSimplex.objEquiv.injective; ext j; rfl
  · change (stdSimplex.δ (n := 0) 0).app m a = RealizedPrism.endpointSimplex true m
    rw [stdSimplex.δ_zero_eq_const]
    apply stdSimplex.objEquiv.injective; ext j; rfl

private theorem face_comp_braiding (T : SSet.{u}) (right : Bool) :
    RealizedPrism.face T right ≫ (β_ (Δ[1] : SSet.{u}) T).hom =
      if right then SSet.ι₁ else SSet.ι₀ := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro x
  have hf : (RealizedPrism.face T right).app m x = (RealizedPrism.endpointSimplex right m, x) :=
    RealizedPrism.face_app right m x
  change ((RealizedPrism.face T right).app m x).swap = _
  rw [hf]
  cases right
  · refine Prod.ext rfl ?_
    apply stdSimplex.objEquiv.injective; ext j; rfl
  · refine Prod.ext rfl ?_
    apply stdSimplex.objEquiv.injective; ext j; rfl

private def pointProdIso (T : SSet.{u}) : (Δ[0] : SSet.{u}) ⊗ T ≅ T where
  hom := snd (Δ[0] : SSet.{u}) T
  inv := lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  inv_hom_id := by simp

private theorem face_eq_pointProdIso_inv_comp (T : SSet.{u}) (right : Bool) :
    RealizedPrism.face T right =
      (pointProdIso T).inv ≫ (RealizedPrism.endpointInclusion.{u} right ▷ T) := by
  rw [endpointInclusion_whiskerRight_eq_face, ← Category.assoc]
  change RealizedPrism.face T right = ((pointProdIso T).inv ≫ (pointProdIso T).hom) ≫ _
  rw [Iso.inv_hom_id, Category.id_comp]

/-- Transporting a strict lift along a homotopy of boundary squares against a Kan fibration.
When `start = false`, a lift at `0` transports to a lift at `1`; when `start = true`, a lift at
`1` transports to a lift at `0`. -/
theorem hasStrictLift_of_squareHomotopy_of_fibration {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} (start : Bool)
    {u₀ u₁ : (∂Δ[n] : SSet.{u}) ⟶ E} {v₀ v₁ : (Δ[n] : SSet.{u}) ⟶ B}
    (H_E : (Δ[1] : SSet.{u}) ⊗ ∂Δ[n] ⟶ E) (H_B : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ B)
    (hE₀ : RealizedPrism.face (∂Δ[n] : SSet.{u}) start ≫ H_E = u₀)
    (hE₁ : RealizedPrism.face (∂Δ[n] : SSet.{u}) (!start) ≫ H_E = u₁)
    (hB₀ : RealizedPrism.face (Δ[n] : SSet.{u}) start ≫ H_B = v₀)
    (hB₁ : RealizedPrism.face (Δ[n] : SSet.{u}) (!start) ≫ H_B = v₁)
    (hcomm : ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫ H_B = H_E ≫ p)
    (hl : HasStrictLift p u₀ v₀) :
    HasStrictLift p u₁ v₁ := by
  obtain ⟨l₀, hl₀₁, hl₀₂⟩ := hl
  let e := RealizedPrism.endpointInclusion.{u} start
  let ι := (SSet.boundary.{u} n).ι
  let P := PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) e ι
  have he : anodyneExtensions e := anodyneExtensions_endpointInclusion start
  have hP_anod : anodyneExtensions P.ι := anodyneExtensions_pushoutObjObjι' P he
  let topMap : (Δ[0] : SSet.{u}) ⊗ Δ[n] ⟶ E := (pointProdIso Δ[n]).hom ≫ l₀
  have hcompat : (e ▷ ∂Δ[n]) ≫ H_E = (Δ[0] ◁ ι) ≫ topMap := by
    rw [endpointInclusion_whiskerRight_eq_face, Category.assoc, hE₀, ← hl₀₁]
    change snd (Δ[0] : SSet.{u}) ∂Δ[n] ≫ ι ≫ l₀ =
      ((Δ[0] : SSet.{u}) ◁ ι) ≫ snd (Δ[0] : SSet.{u}) Δ[n] ≫ l₀
    rw [whiskerLeft_snd_assoc]
  let desc : P.pt ⟶ E := P.isPushout.desc H_E topMap hcompat
  have hsq : CommSq desc P.ι p H_B := ⟨by
    apply P.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, P.inl_ι_assoc]
      exact hcomm.symm
    · rw [← Category.assoc, P.isPushout.inr_desc, P.inr_ι_assoc]
      change snd (Δ[0] : SSet.{u}) Δ[n] ≫ l₀ ≫ p = (e ▷ Δ[n]) ≫ H_B
      rw [hl₀₂, endpointInclusion_whiskerRight_eq_face, Category.assoc, hB₀]⟩
  have hlift := hP_anod p ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
  obtain ⟨fill⟩ := (hlift.sq_hasLift hsq).exists_lift
  let L : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ E := fill.l
  have hL_side : ((Δ[1] : SSet.{u}) ◁ ι) ≫ L = H_E := by
    change ((curriedTensor SSet.{u}).obj Δ[1]).map ι ≫ L = H_E
    rw [← P.inl_ι, Category.assoc, fill.fac_left, P.isPushout.inl_desc]
  refine ⟨RealizedPrism.face Δ[n] (!start) ≫ L, ?_, ?_⟩
  · rw [← Category.assoc, ← RealizedPrism.face_naturality, Category.assoc, hL_side, hE₁]
  · rw [Category.assoc, fill.fac_right, hB₁]

/-- For a Kan fibration, simplicial relative lifting implies strict lifting. -/
theorem hasStrictLift_of_simplicialRelLift_of_fibration {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} {u : (∂Δ[n] : SSet.{u}) ⟶ E} {v : (Δ[n] : SSet.{u}) ⟶ B}
    (h : HasSimplicialRelLift p u v) : HasStrictLift p u v := by
  obtain ⟨l, H, hl, h0, h1, hside⟩ := h
  exact hasStrictLift_of_squareHomotopy_of_fibration p false
    (snd (Δ[1] : SSet.{u}) ∂Δ[n] ≫ u) H
    (by rw [RealizedPrism.face_snd_assoc]) (by rw [RealizedPrism.face_snd_assoc])
    h0 h1 (by rw [Category.assoc]; exact hside) ⟨l, hl, rfl⟩

/-- For any morphism `f : X ⟶ Y` between Kan complexes factored as `i ≫ p` with `i` anodyne and
`p` a Kan fibration, simplicial relative lifting along `f` is equivalent to strict lifting along
`p`. -/
theorem hasSimplicialRelLift_iff_kanFactor_strictLift {X E Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y} {i : X ⟶ E} {p : E ⟶ Y}
    (fac : i ≫ p = f) (hi : anodyneExtensions i) [Fibration p] {n : ℕ}
    {u : (∂Δ[n] : SSet.{u}) ⟶ X} {v : (Δ[n] : SSet.{u}) ⟶ Y} :
    HasSimplicialRelLift f u v ↔ HasStrictLift p (u ≫ i) v := by
  constructor
  · rintro ⟨l, H, hl, h0, h1, hside⟩
    apply hasStrictLift_of_simplicialRelLift_of_fibration p
    refine ⟨l ≫ i, H, by rw [← Category.assoc, hl], ?_, h1, ?_⟩
    · rw [Category.assoc, fac]; exact h0
    · rw [Category.assoc, fac]; exact hside
  · rintro ⟨lE, hl₁, hl₂⟩
    let : E.KanComplex := isFibrant_of_fibration p
    obtain ⟨r, hr, K, hK₀, hK₁, hKside⟩ := exists_relativeDeformationRetraction_of_anodyne i hi
    let H : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ Y :=
      (β_ (Δ[1] : SSet.{u}) Δ[n]).hom ≫ (lE ▷ (Δ[1] : SSet.{u})) ≫ K ≫ p
    refine ⟨lE ≫ r, H, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hl₁, Category.assoc, hr, Category.comp_id]
    · dsimp only [H]
      rw [← Category.assoc, face_comp_braiding Δ[n] false]
      change SSet.ι₀ ≫ (lE ▷ (Δ[1] : SSet.{u})) ≫ K ≫ p = _
      have hι₀ : SSet.ι₀ ≫ (lE ▷ (Δ[1] : SSet.{u})) = lE ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      rw [← Category.assoc, hι₀, Category.assoc, ← Category.assoc SSet.ι₀, hK₀,
        Category.assoc, Category.assoc, fac]
    · dsimp only [H]
      rw [← Category.assoc, face_comp_braiding Δ[n] true]
      change SSet.ι₁ ≫ (lE ▷ (Δ[1] : SSet.{u})) ≫ K ≫ p = _
      have hι₁ : SSet.ι₁ ≫ (lE ▷ (Δ[1] : SSet.{u})) = lE ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      rw [← Category.assoc, hι₁, Category.assoc, ← Category.assoc SSet.ι₁, hK₁,
        Category.id_comp, hl₂]
    · dsimp only [H]
      rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
        ← Category.assoc ((SSet.boundary n).ι ▷ _), ← comp_whiskerRight, hl₁, comp_whiskerRight,
        Category.assoc, ← Category.assoc (i ▷ _), hKside, Category.assoc, fac]
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩; rfl

/-- Transporting simplicial relative lifts along a homotopy of boundary squares between Kan
complexes. -/
theorem hasSimplicialRelLift_of_squareHomotopy {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) {n : ℕ} (start : Bool)
    {u₀ u₁ : (∂Δ[n] : SSet.{u}) ⟶ X} {v₀ v₁ : (Δ[n] : SSet.{u}) ⟶ Y}
    (H_X : (Δ[1] : SSet.{u}) ⊗ ∂Δ[n] ⟶ X) (H_Y : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ Y)
    (hX₀ : RealizedPrism.face (∂Δ[n] : SSet.{u}) start ≫ H_X = u₀)
    (hX₁ : RealizedPrism.face (∂Δ[n] : SSet.{u}) (!start) ≫ H_X = u₁)
    (hY₀ : RealizedPrism.face (Δ[n] : SSet.{u}) start ≫ H_Y = v₀)
    (hY₁ : RealizedPrism.face (Δ[n] : SSet.{u}) (!start) ≫ H_Y = v₁)
    (hcomm : ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫ H_Y = H_X ≫ f)
    (hl : HasSimplicialRelLift f u₀ v₀) :
    HasSimplicialRelLift f u₁ v₁ := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let F := factorizationData J.rlp.llp J.rlp f
  let : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  rw [hasSimplicialRelLift_iff_kanFactor_strictLift F.fac F.hi] at hl ⊢
  exact hasStrictLift_of_squareHomotopy_of_fibration F.p start (H_X ≫ F.i) H_Y
    (by rw [← Category.assoc, hX₀]) (by rw [← Category.assoc, hX₁]) hY₀ hY₁
    (by rw [Category.assoc, F.fac]; exact hcomm) hl

/-! ### Section 5: Invariance under geometric weak equivalences -/

/-- Strict lifting against a Kan fibration between Kan complexes is invariant under squares whose
horizontal maps are geometric weak equivalences. -/
theorem hasStrictLift_iff_of_weakEquivFibrationSquare {E B E' B' : SSet.{u}}
    [B.KanComplex] [B'.KanComplex] {p : E ⟶ B} {p' : E' ⟶ B'} [Fibration p] [Fibration p']
    {a : E ⟶ E'} {b : B ⟶ B'} (w : p ≫ b = a ≫ p')
    (ha : simplicialGeometricWeakEquivalences a) (hb : simplicialGeometricWeakEquivalences b)
    {n : ℕ} {u : (∂Δ[n] : SSet.{u}) ⟶ E} {v : (Δ[n] : SSet.{u}) ⟶ B}
    (hsq : (SSet.boundary n).ι ≫ v = u ≫ p) :
    HasStrictLift p u v ↔ HasStrictLift p' (u ≫ a) (v ≫ b) := by
  constructor
  · rintro ⟨l, hl₁, hl₂⟩
    exact ⟨l ≫ a, by rw [← Category.assoc, hl₁], by rw [Category.assoc, ← w, ← Category.assoc, hl₂]⟩
  · rintro ⟨l', hl'₁, hl'₂⟩
    let : E.KanComplex := isFibrant_of_fibration p
    let : E'.KanComplex := isFibrant_of_fibration p'
    have hbInv : HasSimplicialHomotopyInverse b :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan b).1
        (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences b hb)
    let Q := pullback b p'
    let q : Q ⟶ B := pullback.fst b p'
    let π : Q ⟶ E' := pullback.snd b p'
    have hπInv : HasSimplicialHomotopyInverse π :=
      hasSimplicialHomotopyInverse_pullback_snd_of_fibration b p' hbInv
    have hπWe : simplicialGeometricWeakEquivalences π :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse hπInv
    let φ : E ⟶ Q := pullback.lift p a w
    have hφq : φ ≫ q = p := pullback.lift_fst p a w
    have hφπ : φ ≫ π = a := pullback.lift_snd p a w
    have hφWe : simplicialGeometricWeakEquivalences φ := by
      rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
      let : IsIso (toKanHomotopyCategory.map a) :=
        isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences a ha
      let : IsIso (toKanHomotopyCategory.map π) :=
        isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences π hπWe
      have hcomp : toKanHomotopyCategory.map φ ≫ toKanHomotopyCategory.map π =
          toKanHomotopyCategory.map a := by rw [← Functor.map_comp, hφπ]
      have : IsIso (toKanHomotopyCategory.map φ ≫ toKanHomotopyCategory.map π) := by
        rw [hcomp]; infer_instance
      exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map π)
    let J := SSet.modelCategoryQuillen.J.{u}
    let F := factorizationData J.rlp.llp J.rlp φ
    let : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
    have hFiWe : simplicialGeometricWeakEquivalences F.i :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences F.i).1 F.hi |>.2
    have hFpWe : simplicialGeometricWeakEquivalences F.p := by
      rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
      let : IsIso (toKanHomotopyCategory.map φ) :=
        isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences φ hφWe
      let : IsIso (toKanHomotopyCategory.map F.i) :=
        isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences F.i hFiWe
      have : IsIso (toKanHomotopyCategory.map F.i ≫ toKanHomotopyCategory.map F.p) := by
        rw [← Functor.map_comp, F.fac]; infer_instance
      exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map F.i) _
    have hFpTriv : (monomorphisms SSet.{u}).rlp F.p :=
      (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration F.p).2 hFpWe
    -- Retract `F.Z` onto `E` over `B`.
    have hretSq : CommSq (𝟙 E) F.i p (F.p ≫ q) := ⟨by
      rw [Category.id_comp, ← Category.assoc, F.fac, hφq]⟩
    have hretLift := F.hi p ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
    obtain ⟨ret⟩ := (hretLift.sq_hasLift hretSq).exists_lift
    -- Lift `(u ≫ F.i, (v, l'))` along the trivial Kan fibration `F.p`.
    let lQ : (Δ[n] : SSet.{u}) ⟶ Q := pullback.lift v l' hl'₂.symm
    have hsqZ : CommSq (u ≫ F.i) (SSet.boundary n).ι F.p lQ := ⟨by
      apply pullback.hom_ext
      · simp only [Category.assoc, lQ, pullback.lift_fst]
        rw [← Category.assoc F.i, F.fac, hφq, hsq]
      · simp only [Category.assoc, lQ, pullback.lift_snd]
        rw [← Category.assoc F.i, F.fac, hφπ, hl'₁]⟩
    have hZLift := hFpTriv (SSet.boundary n).ι (monomorphisms.infer_property _)
    obtain ⟨lZ⟩ := (hZLift.sq_hasLift hsqZ).exists_lift
    refine ⟨lZ.l ≫ ret.l, ?_, ?_⟩
    · rw [← Category.assoc, lZ.fac_left, Category.assoc, ret.fac_left, Category.comp_id]
    · rw [Category.assoc, ret.fac_right, ← Category.assoc, lZ.fac_right, pullback.lift_fst]

/-- Simplicial relative lifting between Kan complexes is invariant under squares whose horizontal
maps are geometric weak equivalences. -/
theorem hasSimplicialRelLift_iff_of_weakEquivSquare {X Y X' Y' : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f')
    (ha : simplicialGeometricWeakEquivalences a) (hb : simplicialGeometricWeakEquivalences b)
    {n : ℕ} {u : (∂Δ[n] : SSet.{u}) ⟶ X} {v : (Δ[n] : SSet.{u}) ⟶ Y}
    (hsq : (SSet.boundary n).ι ≫ v = u ≫ f) :
    HasSimplicialRelLift f u v ↔ HasSimplicialRelLift f' (u ≫ a) (v ≫ b) := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let F := factorizationData J.rlp.llp J.rlp f
  let F' := factorizationData J.rlp.llp J.rlp f'
  let : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  let : Fibration F'.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F'.hp
  have hsqLift : CommSq (a ≫ F'.i) F.i F'.p (F.p ≫ b) := ⟨by
    rw [Category.assoc, F'.fac, ← Category.assoc, F.fac, w]⟩
  have hlift := F.hi F'.p ((SSet.modelCategoryQuillen.fibration_iff F'.p).1 inferInstance)
  obtain ⟨fill⟩ := (hlift.sq_hasLift hsqLift).exists_lift
  have hãWe : simplicialGeometricWeakEquivalences fill.l := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    let : IsIso (toKanHomotopyCategory.map a) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences a ha
    let : IsIso (toKanHomotopyCategory.map F.i) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions F.hi
    let : IsIso (toKanHomotopyCategory.map F'.i) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions F'.hi
    have : IsIso (toKanHomotopyCategory.map F.i ≫ toKanHomotopyCategory.map fill.l) := by
      rw [← Functor.map_comp, fill.fac_left, Functor.map_comp]; infer_instance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map F.i) _
  rw [hasSimplicialRelLift_iff_kanFactor_strictLift F.fac F.hi,
    hasSimplicialRelLift_iff_kanFactor_strictLift F'.fac F'.hi,
    hasStrictLift_iff_of_weakEquivFibrationSquare fill.fac_right.symm hãWe hb
      (by rw [Category.assoc, F.fac]; exact hsq),
    Category.assoc, fill.fac_left, Category.assoc]

/-- For a Kan fibration between Kan complexes, simplicial relative lifting is equivalent to strict
lifting. -/
theorem hasSimplicialRelLift_iff_strictLift_of_fibration {E B : SSet.{u}}
    [E.KanComplex] [B.KanComplex] (p : E ⟶ B) [Fibration p] {n : ℕ}
    {u : (∂Δ[n] : SSet.{u}) ⟶ E} {v : (Δ[n] : SSet.{u}) ⟶ B} :
    HasSimplicialRelLift p u v ↔ HasStrictLift p u v :=
  ⟨hasStrictLift_of_simplicialRelLift_of_fibration p, HasStrictLift.toSimplicialRelLift⟩

/-- Topological relative lifting along realized maps in `SSet.{u}` is invariant under commutative
squares whose horizontal maps are geometric weak equivalences. -/
theorem hasTopologicalSimplexRelLift_iff_of_weakEquivSquare {X Y X' Y' : SSet.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f')
    (ha : simplicialGeometricWeakEquivalences a) (hb : simplicialGeometricWeakEquivalences b)
    {n : ℕ} {u : |(∂Δ[n] : SSet.{u})| ⟶ |X|} {v : |(Δ[n] : SSet.{u})| ⟶ |Y|}
    (hsq : toTop.map (SSet.boundary n).ι ≫ v = u ≫ toTop.map f) :
    HasTopologicalSimplexRelLift (toTop.map f) u v ↔
      HasTopologicalSimplexRelLift (toTop.map f') (u ≫ toTop.map a) (v ≫ toTop.map b) := by
  have hw_top : toTop.map f ≫ toTop.map b = toTop.map a ≫ toTop.map f' := by
    rw [← toTop.map_comp, ← toTop.map_comp, w]
  have hsq' : toTop.map (SSet.boundary n).ι ≫ (v ≫ toTop.map b) =
      (u ≫ toTop.map a) ≫ toTop.map f' := by
    rw [← Category.assoc, hsq, Category.assoc, hw_top, Category.assoc]
  rw [hasTopologicalSimplexRelLift_iff_simplicialRelLift _ u v,
    hasTopologicalSimplexRelLift_iff_simplicialRelLift _ _ _,
    sSetTopAdj.homEquiv_naturality_right, sSetTopAdj.homEquiv_naturality_right]
  let : (TopCat.toSSet.obj |X|).KanComplex := singularSet_kanComplex _
  let : (TopCat.toSSet.obj |Y|).KanComplex := singularSet_kanComplex _
  let : (TopCat.toSSet.obj |X'|).KanComplex := singularSet_kanComplex _
  let : (TopCat.toSSet.obj |Y'|).KanComplex := singularSet_kanComplex _
  have hw_sing : TopCat.toSSet.map (toTop.map f) ≫ TopCat.toSSet.map (toTop.map b) =
      TopCat.toSSet.map (toTop.map a) ≫ TopCat.toSSet.map (toTop.map f') := by
    rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, hw_top]
  have ha' : simplicialGeometricWeakEquivalences (TopCat.toSSet.map (toTop.map a)) :=
    (singular_map_weakEquivalence_iff _).2 ha
  have hb' : simplicialGeometricWeakEquivalences (TopCat.toSSet.map (toTop.map b)) :=
    (singular_map_weakEquivalence_iff _).2 hb
  have hsq_sing : (SSet.boundary n).ι ≫ sSetTopAdj.homEquiv _ _ v =
      sSetTopAdj.homEquiv _ _ u ≫ TopCat.toSSet.map (toTop.map f) := by
    rw [← sSetTopAdj.homEquiv_naturality_left, ← sSetTopAdj.homEquiv_naturality_right]
    exact congrArg (sSetTopAdj.homEquiv _ _) hsq
  exact hasSimplicialRelLift_iff_of_weakEquivSquare hw_sing ha' hb' hsq_sing

/-- For a Kan fibration between Kan complexes, realized topological relative lifting on a
simplicial square is equivalent to strict simplicial lifting. -/
theorem hasTopologicalSimplexRelLift_iff_strictLift_of_fibration {E B : SSet.{u}}
    [E.KanComplex] [B.KanComplex] (p : E ⟶ B) [Fibration p] {n : ℕ}
    {u : (∂Δ[n] : SSet.{u}) ⟶ E} {v : (Δ[n] : SSet.{u}) ⟶ B}
    (hsq : (SSet.boundary n).ι ≫ v = u ≫ p) :
    HasTopologicalSimplexRelLift (toTop.map p) (toTop.map u) (toTop.map v) ↔
      HasStrictLift p u v := by
  rw [hasTopologicalSimplexRelLift_iff_simplicialRelLift]
  have hu : sSetTopAdj.homEquiv _ _ (toTop.map u) = u ≫ sSetTopAdj.unit.app E := by
    rw [Adjunction.homEquiv_unit]
    exact (sSetTopAdj.unit.naturality u).symm
  have hv : sSetTopAdj.homEquiv _ _ (toTop.map v) = v ≫ sSetTopAdj.unit.app B := by
    rw [Adjunction.homEquiv_unit]
    exact (sSetTopAdj.unit.naturality v).symm
  rw [hu, hv]
  let : (TopCat.toSSet.obj |E|).KanComplex := singularSet_kanComplex _
  let : (TopCat.toSSet.obj |B|).KanComplex := singularSet_kanComplex _
  have hw : p ≫ sSetTopAdj.unit.app B =
      sSetTopAdj.unit.app E ≫ TopCat.toSSet.map (toTop.map p) :=
    sSetTopAdj.unit.naturality p
  have heq := @hasSimplicialRelLift_iff_of_weakEquivSquare E B
    ((toTop ⋙ TopCat.toSSet).obj E) ((toTop ⋙ TopCat.toSSet).obj B)
    inferInstance inferInstance (singularSet_kanComplex |E|) (singularSet_kanComplex |B|)
    p (TopCat.toSSet.map (toTop.map p)) (sSetTopAdj.unit.app E) (sSetTopAdj.unit.app B)
    hw (simplicialGeometricWeakEquivalences_unit E) (simplicialGeometricWeakEquivalences_unit B)
    n u v hsq
  exact heq.symm.trans (hasSimplicialRelLift_iff_strictLift_of_fibration p)

/-- Pulling back a boundary square across a commutative square of Kan complexes whose horizontal
maps are geometric weak equivalences, up to a two-step homotopy of squares in the target. -/
theorem exists_pullbackSquare_of_weakEquivSquare {X Y X' Y' : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f')
    (ha : simplicialGeometricWeakEquivalences a) (hb : simplicialGeometricWeakEquivalences b)
    {n : ℕ} (u' : (∂Δ[n] : SSet.{u}) ⟶ X') (v' : (Δ[n] : SSet.{u}) ⟶ Y')
    (hsq' : (SSet.boundary n).ι ≫ v' = u' ≫ f') :
    ∃ (u : (∂Δ[n] : SSet.{u}) ⟶ X) (v : (Δ[n] : SSet.{u}) ⟶ Y)
      (v₁ : (Δ[n] : SSet.{u}) ⟶ Y')
      (L : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ Y')
      (H_X : (Δ[1] : SSet.{u}) ⊗ ∂Δ[n] ⟶ X')
      (H_Y : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ Y'),
      (SSet.boundary n).ι ≫ v = u ≫ f ∧
      RealizedPrism.face (Δ[n] : SSet.{u}) false ≫ L = v ≫ b ∧
      RealizedPrism.face (Δ[n] : SSet.{u}) true ≫ L = v₁ ∧
      ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫ L =
        snd (Δ[1] : SSet.{u}) ∂Δ[n] ≫ ((u ≫ a) ≫ f') ∧
      RealizedPrism.face (∂Δ[n] : SSet.{u}) false ≫ H_X = u ≫ a ∧
      RealizedPrism.face (∂Δ[n] : SSet.{u}) true ≫ H_X = u' ∧
      RealizedPrism.face (Δ[n] : SSet.{u}) false ≫ H_Y = v₁ ∧
      RealizedPrism.face (Δ[n] : SSet.{u}) true ≫ H_Y = v' ∧
      ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫ H_Y = H_X ≫ f' := by
  obtain ⟨r_a, _, ⟨K_a⟩⟩ :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan a).1
      (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences a ha)
  let u : (∂Δ[n] : SSet.{u}) ⟶ X := u' ≫ r_a
  let H_X : (Δ[1] : SSet.{u}) ⊗ ∂Δ[n] ⟶ X' :=
    (β_ (Δ[1] : SSet.{u}) ∂Δ[n]).hom ≫ (u' ▷ (Δ[1] : SSet.{u})) ≫ K_a.h
  have hX₀ : RealizedPrism.face (∂Δ[n] : SSet.{u}) false ≫ H_X = u ≫ a := by
    dsimp only [H_X, u]
    rw [← Category.assoc, face_comp_braiding ∂Δ[n] false]
    change SSet.ι₀ ≫ (u' ▷ (Δ[1] : SSet.{u})) ≫ K_a.h = _
    have hι₀ : SSet.ι₀ ≫ (u' ▷ (Δ[1] : SSet.{u})) = u' ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [← Category.assoc, hι₀, Category.assoc, K_a.h₀, Category.assoc]
  have hX₁ : RealizedPrism.face (∂Δ[n] : SSet.{u}) true ≫ H_X = u' := by
    dsimp only [H_X]
    rw [← Category.assoc, face_comp_braiding ∂Δ[n] true]
    change SSet.ι₁ ≫ (u' ▷ (Δ[1] : SSet.{u})) ≫ K_a.h = _
    have hι₁ : SSet.ι₁ ≫ (u' ▷ (Δ[1] : SSet.{u})) = u' ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [← Category.assoc, hι₁, Category.assoc, K_a.h₁, Category.comp_id]
  -- Extend `(H_X ≫ f', v')` to `H_Y : Δ[1] ⊗ Δ[n] ⟶ Y'` using the anodyne prism inclusion.
  let e := RealizedPrism.endpointInclusion.{u} true
  let ι := (SSet.boundary.{u} n).ι
  let P := PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) e ι
  have hP_anod : anodyneExtensions P.ι :=
    anodyneExtensions_pushoutObjObjι' P (anodyneExtensions_endpointInclusion true)
  let topMap : (Δ[0] : SSet.{u}) ⊗ Δ[n] ⟶ Y' := (pointProdIso Δ[n]).hom ≫ v'
  have hcompat : (e ▷ ∂Δ[n]) ≫ (H_X ≫ f') = (Δ[0] ◁ ι) ≫ topMap := by
    rw [endpointInclusion_whiskerRight_eq_face, Category.assoc, ← Category.assoc _ H_X, hX₁, ← hsq']
    change snd (Δ[0] : SSet.{u}) ∂Δ[n] ≫ ι ≫ v' =
      ((Δ[0] : SSet.{u}) ◁ ι) ≫ snd (Δ[0] : SSet.{u}) Δ[n] ≫ v'
    rw [whiskerLeft_snd_assoc]
  let desc : P.pt ⟶ Y' := P.isPushout.desc (H_X ≫ f') topMap hcompat
  have hsqY : CommSq desc P.ι (terminal.from Y') (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hliftY := hP_anod (terminal.from Y') (mem_fibrations _)
  obtain ⟨fillY⟩ := (hliftY.sq_hasLift hsqY).exists_lift
  let H_Y : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ Y' := fillY.l
  have hHY_side : ((Δ[1] : SSet.{u}) ◁ ι) ≫ H_Y = H_X ≫ f' := by
    change ((curriedTensor SSet.{u}).obj Δ[1]).map ι ≫ H_Y = H_X ≫ f'
    rw [← P.inl_ι, Category.assoc, fillY.fac_left, P.isPushout.inl_desc]
  have hHY_top : RealizedPrism.face (Δ[n] : SSet.{u}) true ≫ H_Y = v' := by
    rw [face_eq_pointProdIso_inv_comp]
    have h1 : (e ▷ Δ[n]) ≫ H_Y = topMap := by
      change ((curriedTensor SSet.{u}).map e).app Δ[n] ≫ H_Y = topMap
      rw [← P.inr_ι, Category.assoc, fillY.fac_left, P.isPushout.inr_desc]
    rw [Category.assoc, h1]
    change (pointProdIso Δ[n]).inv ≫ (pointProdIso Δ[n]).hom ≫ v' = v'
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let v₁ : (Δ[n] : SSet.{u}) ⟶ Y' := RealizedPrism.face (Δ[n] : SSet.{u}) false ≫ H_Y
  have hv₁ : ι ≫ v₁ = (u ≫ f) ≫ b := by
    dsimp only [v₁]
    rw [← Category.assoc, ← RealizedPrism.face_naturality, Category.assoc, hHY_side,
      ← Category.assoc, hX₀, Category.assoc, ← w]
    simp only [u, Category.assoc]
  -- Lift `(u ≫ f, v₁)` along the weak equivalence `b : Y ⟶ Y'` up to rel-boundary homotopy.
  have hbRel : HasSimplicialRelLift b (u ≫ f) v₁ := by
    let J := SSet.modelCategoryQuillen.J.{u}
    let Fb := factorizationData J.rlp.llp J.rlp b
    let : Fibration Fb.p := (SSet.modelCategoryQuillen.fibration_iff _).2 Fb.hp
    have hFbpWe : simplicialGeometricWeakEquivalences Fb.p := by
      rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
      let : IsIso (toKanHomotopyCategory.map b) :=
        isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences b hb
      let : IsIso (toKanHomotopyCategory.map Fb.i) :=
        isIso_toKanHomotopyCategory_map_of_anodyneExtensions Fb.hi
      have : IsIso (toKanHomotopyCategory.map Fb.i ≫ toKanHomotopyCategory.map Fb.p) := by
        rw [← Functor.map_comp, Fb.fac]; infer_instance
      exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map Fb.i) _
    have hFbpTriv : (monomorphisms SSet.{u}).rlp Fb.p :=
      (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration Fb.p).2 hFbpWe
    rw [hasSimplicialRelLift_iff_kanFactor_strictLift Fb.fac Fb.hi]
    have hsqb : CommSq (u ≫ f ≫ Fb.i) ι Fb.p v₁ := ⟨by
      simp only [Category.assoc, Fb.fac]
      exact hv₁.symm⟩
    have hblift := hFbpTriv ι (monomorphisms.infer_property _)
    obtain ⟨lb⟩ := (hblift.sq_hasLift hsqb).exists_lift
    exact ⟨lb.l, by simpa [Category.assoc] using lb.fac_left, lb.fac_right⟩
  obtain ⟨v, L, hv, hL₀, hL₁, hLside⟩ := hbRel
  refine ⟨u, v, v₁, L, H_X, H_Y, hv, hL₀, hL₁, ?_, hX₀, hX₁, rfl, hHY_top, hHY_side⟩
  rw [Category.assoc, ← w, ← Category.assoc]
  exact hLside

end

end HigherToposTheory.LocalModelStructure
