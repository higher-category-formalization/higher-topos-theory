module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Connected components of a simplicial abelian group

At the simplicial enrichment in HTT §4.4.5.1 (April 2017, printed p. 303),
computing the components of the original simplicial abelian mapping group
requires the normalized degree-zero quotient. The boundary subgroup is the
image of the zeroth face on the kernel of the first face. This module proves
the component criterion for arbitrary simplicial abelian groups, naturally
in their actual simplicial maps.

Adapted from [Yonoha's verified Hub #3780 handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3780#issuecomment-7977453513).
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

namespace HigherToposTheory.SimplicialAbelianComponents

universe u

variable (A : SimplicialObject AddCommGrpCat.{u})

/-- Forget the additive group structures degreewise, preserving the original simplicial set. -/
abbrev underlyingSSet : SSet.{u} := A ⋙ forget AddCommGrpCat

/-- The original group in simplicial degree zero. -/
abbrev vertexGroup := A.obj (op ⦋0⦌)

/-- The original group in simplicial degree one. -/
abbrev edgeGroup := A.obj (op ⦋1⦌)

/-- The two original face homomorphisms. -/
abbrev face (i : Fin 2) : edgeGroup A →+ vertexGroup A := (A.δ i).hom

/-- The original degeneracy homomorphism from degree zero to degree one. -/
abbrev degeneracy : vertexGroup A →+ edgeGroup A := (A.σ (0 : Fin 1)).hom

lemma face_zero_degeneracy (x : vertexGroup A) : face A 0 (degeneracy A x) = x :=
  ConcreteCategory.congr_hom (A.δ_comp_σ_self (i := (0 : Fin 1))) x

lemma face_one_degeneracy (x : vertexGroup A) : face A 1 (degeneracy A x) = x :=
  ConcreteCategory.congr_hom (A.δ_comp_σ_succ (i := (0 : Fin 1))) x

/-- The image under the zeroth face of the kernel of the first face. This is
the degree-zero boundary subgroup of the normalized Moore complex. -/
def boundarySubgroup : AddSubgroup (vertexGroup A) := (face A 1).ker.map (face A 0)

/-- The quotient of the original vertex group by the normalized boundaries. -/
abbrev degreeZeroQuotient := vertexGroup A ⧸ boundarySubgroup A

/-- The original quotient homomorphism. -/
abbrev quotientMap : vertexGroup A →+ degreeZeroQuotient A :=
  QuotientAddGroup.mk' (boundarySubgroup A)

lemma quotientMap_eq_iff (x y : vertexGroup A) :
    quotientMap A x = quotientMap A y ↔ y - x ∈ boundarySubgroup A := by
  change QuotientAddGroup.mk x = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq]
  simp only [sub_eq_add_neg, add_comm]

/-- An actual edge from `x` to `y` exists exactly when `y - x` is a normalized
boundary. Subtract the degeneracy of the source to normalize the edge, and
add it back to construct an edge from a normalized witness. -/
lemma edge_iff (x y : vertexGroup A) :
    Nonempty (SSet.Edge (X := underlyingSSet A) x y) ↔ y - x ∈ boundarySubgroup A := by
  constructor
  · rintro ⟨e⟩
    let w : edgeGroup A := e.edge
    have h₁ : face A 1 w = x := e.src_eq
    have h₀ : face A 0 w = y := e.tgt_eq
    refine ⟨w - degeneracy A x, ?_, ?_⟩
    · change face A 1 (w - degeneracy A x) = 0
      rw [map_sub, face_one_degeneracy, h₁, sub_self]
    · change face A 0 (w - degeneracy A x) = y - x
      rw [map_sub, face_zero_degeneracy, h₀]
  · rintro ⟨z, hz, h⟩
    change face A 1 z = 0 at hz
    change face A 0 z = y - x at h
    refine ⟨SSet.Edge.mk (X := underlyingSSet A) (z + degeneracy A x) ?_ ?_⟩
    · change face A 1 (z + degeneracy A x) = x
      rw [map_add, hz, face_one_degeneracy, zero_add]
    · change face A 0 (z + degeneracy A x) = y
      rw [map_add, h, face_zero_degeneracy, sub_add_cancel]

/-- The original vertex quotient map descends to connected components. -/
def componentToQuotient : (underlyingSSet A).π₀ → degreeZeroQuotient A :=
  SSet.π₀.lift (quotientMap A) (fun x y e => (quotientMap_eq_iff A x y).2 ((edge_iff A x y).1 ⟨e⟩))

@[simp] lemma componentToQuotient_mk (x : vertexGroup A) :
    componentToQuotient A (SSet.π₀.mk x) = quotientMap A x := rfl

/-- Two vertices give the same component precisely when their difference
lies in the normalized degree-zero boundary subgroup. -/
lemma components_iff (x y : vertexGroup A) :
    SSet.π₀.mk (X := underlyingSSet A) x = SSet.π₀.mk y ↔ y - x ∈ boundarySubgroup A := by
  constructor
  · intro he
    exact (quotientMap_eq_iff A x y).1 (congrArg (componentToQuotient A) he)
  · intro h
    obtain ⟨e⟩ := (edge_iff A x y).2 h
    exact SSet.π₀.sound e

/-- The original connected components are equivalent to the actual additive quotient. -/
noncomputable def componentsEquiv : (underlyingSSet A).π₀ ≃ degreeZeroQuotient A :=
  Equiv.ofBijective (componentToQuotient A) ⟨by
    intro a b
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    exact fun h => (components_iff A x y).2 ((quotientMap_eq_iff A x y).1 h), by
    intro b
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (boundarySubgroup A) b
    exact ⟨SSet.π₀.mk x, rfl⟩⟩

@[simp] theorem componentsEquiv_mk (x : vertexGroup A) :
    componentsEquiv A (SSet.π₀.mk x) = quotientMap A x := rfl

variable {A} {B : SimplicialObject AddCommGrpCat.{u}}

lemma map_face (f : A ⟶ B) (i : Fin 2) (z : edgeGroup A) :
    (f.app (op ⦋0⦌)).hom (face A i z) = face B i ((f.app (op ⦋1⦌)).hom z) :=
  ConcreteCategory.congr_hom (SimplicialObject.δ_naturality f i) z

/-- The original degree-zero map carries normalized boundaries to normalized boundaries. -/
lemma preserves_boundarySubgroup (f : A ⟶ B) :
    boundarySubgroup A ≤ (boundarySubgroup B).comap (f.app (op ⦋0⦌)).hom := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(f.app (op ⦋1⦌)).hom z, ?_, ?_⟩
  · change face B 1 ((f.app _).hom z) = 0
    rw [← map_face, show face A 1 z = 0 from hz, map_zero]
  · exact (map_face f 0 z).symm

/-- The homomorphism on degree-zero quotients induced by an actual simplicial map. -/
def quotientHom (f : A ⟶ B) : degreeZeroQuotient A →+ degreeZeroQuotient B :=
  QuotientAddGroup.map _ _ (f.app (op ⦋0⦌)).hom (preserves_boundarySubgroup f)

theorem componentsEquiv_natural (f : A ⟶ B) (c : (underlyingSSet A).π₀) :
    componentsEquiv B (SSet.mapπ₀ (Functor.whiskerRight f (forget AddCommGrpCat)) c) =
    quotientHom f (componentsEquiv A c) := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rfl

/-- The coordinate boundary criterion, with its witness in the original degree-one group. -/
theorem components_iff_exists (A : SimplicialObject AddCommGrpCat.{u}) (x y : vertexGroup A) :
    SSet.π₀.mk (X := underlyingSSet A) x = SSet.π₀.mk y ↔
      ∃ z : edgeGroup A, face A 1 z = 0 ∧ face A 0 z = y - x :=
  (components_iff A x y).trans Iff.rfl

/-- Take the actual quotient in degree zero functorially in the simplicial abelian group. -/
def degreeZeroQuotientFunctor : SimplicialObject AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (degreeZeroQuotient A)
  map f := AddCommGrpCat.ofHom (quotientHom f)
  map_id A := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (boundarySubgroup A) c
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (boundarySubgroup _) c
    rfl

/-- Forget the group structures in each degree as a functor. -/
abbrev underlyingFunctor : SimplicialObject AddCommGrpCat.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{u})

/-- The component comparison is a natural isomorphism of the two actual
functors to types; on vertices it is the original quotient map. -/
noncomputable def componentsNaturalIso :
    underlyingFunctor.{u} ⋙ SSet.π₀Functor ≅
      degreeZeroQuotientFunctor ⋙ forget AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun A ↦ (componentsEquiv A).toIso) (fun f ↦ by
    ext c
    exact componentsEquiv_natural f c)

@[simp] theorem componentsNaturalIso_hom_app_mk
    (A : SimplicialObject AddCommGrpCat.{u}) (x : vertexGroup A) :
    componentsNaturalIso.hom.app A (SSet.π₀.mk (X := underlyingSSet A) x) =
      quotientMap A x := rfl

end HigherToposTheory.SimplicialAbelianComponents
