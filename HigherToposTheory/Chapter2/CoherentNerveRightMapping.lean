/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
import LeanFormalizations.Quasicategories.RightMappingTranspose
import LeanFormalizations.Quasicategories.EnrichedOverNerve

/-!
# Right mapping spaces of the coherent nerve

[HTT Proposition 2.2.2.13, p. 78](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=96)
identifies right mapping spaces of the nerve with Q-singular complexes of
the original enriched Homs. The forward map is the transpose of the strict
Book right mapping comparison followed by the actual enriched counit. For a
Kan Hom this composite is a geometric weak equivalence.

This is the implementation for small simplicial categories whose object and
enriching universes are the same. It uses the existing Book realization
adjunction and the strict Book right mapping space.

The private marked adjunction and transpose proofs adapt Keima Akasaka's
[MarkedRealizationAdjunction](https://github.com/higher-category-formalization/lean-formalizations/blob/77ba5b7673b99c4877c883c6e08def5133ce64ae/LeanFormalizations/Quasicategories/MarkedRealizationAdjunction.lean)
and [NerveRightMapping](https://github.com/higher-category-formalization/lean-formalizations/blob/309f342ff8822edbc969eefbce264c323e645ad8/LeanFormalizations/Quasicategories/NerveRightMapping.lean).
Both revisions follow the Book dependency pin. The adaptation keeps the
used proofs private and adds the Book specialization and geometric consumer.
-/

public section

open CategoryTheory EnrichedCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories
open RightMappingComparison CoherentWeight

noncomputable section
attribute [local instance] enrichedFunctorCategory

namespace MarkedRealization

private abbrev P := ordinals.{u}.obj ⦋0⦌

private theorem point_eq (a b : P.{u}) : a = b :=
  congrArg (fun i : Fin 1 ↦ SimplicialThickening.mk (ULift.up.{u} i))
    (Subsingleton.elim (α := Fin 1) (show SimplicialThickening _ from a).as.down
      (show SimplicialThickening _ from b).as.down)

variable {C : SCat.{u}}

private theorem point_ext {F G : P.{u} ⟶ C} (a : P.{u}) (h : F.obj a = G.obj a) : F = G := by
  have ho (b : P.{u}) : F.obj b = G.obj b := by rw [point_eq b a, h]
  refine EnrichedFunctor.ext SSet.{u} ho fun b c ↦ ?_
  rw [point_eq b a, point_eq c a]
  have he : eId SSet.{u} (F.obj a) ≫ eqToHom (by rw [h]) = eId SSet.{u} (G.obj a) := by
    generalize F.obj a = x, G.obj a = y at h ⊢
    subst y
    exact Category.comp_id _
  have eq : eId SSet.{u} a ≫ F.map a a ≫ eqToHom (by rw [h]) =
      eId SSet.{u} a ≫ G.map a a := by
    rw [EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id, he]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  have hf : f = (eId SSet.{u} a).app d PUnit.unit :=
    nerve.ext_of_isThin (C := SimplicialThickening.Path
      (show SimplicialThickening _ from a).as (show SimplicialThickening _ from a).as)
      (funext fun _ ↦ Subsingleton.elim _ _)
  rw [hf]
  exact congrArg (fun k ↦ k.app d PUnit.unit) eq

private def evalPoint (C : SCat.{u}) (a : P.{u}) : (P.{u} ⟶ C) ≃ C where
  toFun F := F.obj a
  invFun X := EnrichedOver.constant SSet.{u} P (ForgetEnrichment.of SSet.{u} X)
  left_inv _ := point_ext a rfl
  right_inv _ := rfl

end MarkedRealization

open MarkedRealization

section MarkedAdjunction

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)
  {N : SCat.{u} ⥤ SSet.{u}} (adj : R ⊣ N) (e : R.obj Δ[0] ≅ ordinals.obj ⦋0⦌)

include e in
/-- On vertices of the nerve, evaluation by the enriched counit is bijective. -/
private theorem bijective_counit_vertex (C : SCat.{u}) :
    Function.Bijective (fun x : (N.obj C) _⦋0⦌ ↦ (adj.counit.app C).obj (vertex R v x)) := by
  let z := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  let a := vertex R v z
  let E : (N.obj C) _⦋0⦌ ≃ C :=
    ((SSet.yonedaEquiv.symm.trans (adj.homEquiv Δ[0] C).symm).trans
      (Iso.homCongr e (Iso.refl C))).trans (evalPoint C (e.hom.obj a))
  refine Eq.mp (congrArg (@Function.Bijective _ C) (funext ?_)) E.bijective
  intro x
  let g := SSet.yonedaEquiv.symm x
  let G := (adj.homEquiv Δ[0] C).symm g
  have hx : g.app (op ⦋0⦌) z = x := by
    unfold z
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    exact SSet.yonedaEquiv.apply_symm_apply x
  have ha : e.inv.obj (e.hom.obj a) = a :=
    congrArg (fun F ↦ F.obj a) e.hom_inv_id
  change G.obj (e.inv.obj (e.hom.obj a)) = _
  rw [ha]
  exact rightMappingAdjoint_vertex v adj g hx

/-- The canonical identification of nerve vertices with objects uses the
actual counit at the realized vertex. -/
private def simplicialAdjunctionVertexEquiv (C : SCat.{u}) : (N.obj C) _⦋0⦌ ≃ C :=
  Equiv.ofBijective _ (bijective_counit_vertex v adj e C)

/-- The bijection evaluates the realized vertex by the actual counit. -/
private theorem simplicialAdjunctionVertexEquiv_apply (C : SCat.{u}) (x : (N.obj C) _⦋0⦌) :
    simplicialAdjunctionVertexEquiv v adj e C x = (adj.counit.app C).obj (vertex R v x) := rfl

/-- The vertex identification commutes with every enriched functor. -/
private theorem simplicialAdjunctionVertexEquiv_naturality {C D : SCat.{u}} (F : C ⟶ D)
    (x : (N.obj C) _⦋0⦌) :
    simplicialAdjunctionVertexEquiv v adj e D ((N.map F).app (op ⦋0⦌) x) =
      F.obj (simplicialAdjunctionVertexEquiv v adj e C x) := by
  rw [simplicialAdjunctionVertexEquiv_apply, simplicialAdjunctionVertexEquiv_apply,
    ← vertex_map R v (N.map F)]
  exact congrArg (fun G ↦ G.obj (vertex R v x)) (adj.counit.naturality F)

variable {K : SSet.{u}} {C : SCat.{u}}

/-- A map has a prescribed value at a marked point if and only if its
adjoint carries the realized point to the corresponding object. -/
private theorem simplicialAdjunction_mark_iff (a : Δ[0] ⟶ K) (x : (N.obj C) _⦋0⦌)
    (g : K ⟶ N.obj C) :
    a ≫ g = SSet.const x ↔
      ((adj.homEquiv K C).symm g).obj (vertex R v (SSet.yonedaEquiv a)) =
        simplicialAdjunctionVertexEquiv v adj e C x := by
  rw [← SSet.yonedaEquiv.injective.eq_iff, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
    rightMappingAdjoint_vertex v adj g rfl]
  exact (simplicialAdjunctionVertexEquiv v adj e C).injective.eq_iff.symm

/-- The realization adjunction restricted to two fixed endpoint conditions.
Neither the source nor the target marks are required to be distinct. -/
private def markedRealizationAdjunctionEquiv (a b : Δ[0] ⟶ K) (x y : (N.obj C) _⦋0⦌) :
    { g : K ⟶ N.obj C // a ≫ g = SSet.const x ∧ b ≫ g = SSet.const y } ≃
      MarkedEnrichedFunctor (vertex R v (SSet.yonedaEquiv a)) (vertex R v (SSet.yonedaEquiv b))
        (simplicialAdjunctionVertexEquiv v adj e C x) (simplicialAdjunctionVertexEquiv v adj e C y) :=
  Equiv.subtypeEquiv (adj.homEquiv K C).symm fun g ↦
    and_congr (simplicialAdjunction_mark_iff v adj e a x g)
      (simplicialAdjunction_mark_iff v adj e b y g)

end MarkedAdjunction

section Transpose

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)
  {N : SCat.{u} ⥤ SSet.{u}} (adj : R ⊣ N)
  (e : SSet.stdSimplex ⋙ R ≅ ordinals) (h : Preserves R)
  {C D : SCat.{u}} (x y : (N.obj C) _⦋0⦌)

/-- Send a marked simplex of the nerve to the forward Hom action of its adjoint. -/
private def nerveRightMappingSimplexEquiv (d : SimplexCategory) :
    (rightMappingSpace x y).obj (op d) ≃ ((rightMappingCoherentWeight R v).obj d ⟶
      ((adj.counit.app C).obj (vertex R v x) ⟶[SSet.{u}]
        (adj.counit.app C).obj (vertex R v y))) :=
  ((rightMappingSpaceSimplexEquiv d x y).trans
    (markedRealizationAdjunctionEquiv v adj (e.app ⦋0⦌)
      (rightMappingWeightSource.app d) (rightMappingWeightTarget.app d) x y)).trans
    (rightMappingCoherentFunctorEquiv v e h d.len _ _)

/-- The prescribed transpose acts by the composite of the three equivalences. -/
private theorem nerveRightMappingSimplexEquiv_apply {d : SimplexCategory}
    (a : (rightMappingSpace x y).obj (op d)) :
    nerveRightMappingSimplexEquiv v adj e h x y d a =
      rightMappingSingularSimplexEquiv v _ d
        ((rightMappingComparisonTranspose v x y
          ((adj.counit.app C).map (vertex R v x) (vertex R v y))).app (op d) a) := by
  have ha := rightMappingComparisonTranspose_nerve_app v adj x y (SSet.yonedaEquiv.symm a)
  rw [Equiv.apply_symm_apply] at ha
  exact ha.symm

include e h in
/-- The transpose of the postcomposed comparison is invertible without fibrancy. -/
private theorem isIso_rightMappingComparisonTranspose_nerve :
    IsIso (rightMappingComparisonTranspose v x y
      ((adj.counit.app C).map (vertex R v x) (vertex R v y))) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨d⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  let E := (nerveRightMappingSimplexEquiv v adj e h x y d).trans
    (rightMappingSingularSimplexEquiv v _ d).symm
  refine Eq.mp (congrArg (@Function.Bijective _ _) (funext ?_)) E.bijective
  intro a
  dsimp only [E, Equiv.trans_apply]
  rw [nerveRightMappingSimplexEquiv_apply,
    Equiv.symm_apply_apply]

/-- Right mapping spaces of a nerve are Q-singular complexes on the corresponding Homs. -/
private def nerveRightMappingIso :
    rightMappingSpace x y ≅ (rightMappingSingular v).obj
      ((adj.counit.app C).obj (vertex R v x) ⟶[SSet.{u}] (adj.counit.app C).obj (vertex R v y)) :=
  letI := isIso_rightMappingComparisonTranspose_nerve v adj e h x y
  asIso (rightMappingComparisonTranspose v x y
    ((adj.counit.app C).map (vertex R v x) (vertex R v y)))

/-- The forward map is the transpose against the actual enriched counit. -/
private theorem nerveRightMappingIso_hom :
    (nerveRightMappingIso v adj e h x y).hom = rightMappingComparisonTranspose v x y
      ((adj.counit.app C).map (vertex R v x) (vertex R v y)) := rfl

/-- Naturality in enriched functors, transporting both object labels. -/
private theorem nerveRightMappingIso_naturality (F : C ⟶ D) :
    rightMappingSpaceMap (N.map F) x y ≫
      (nerveRightMappingIso v adj e h ((N.map F).app (op ⦋0⦌) x)
        ((N.map F).app (op ⦋0⦌) y)).hom =
    (nerveRightMappingIso v adj e h x y).hom ≫ (rightMappingSingular v).map
      (homMap F (simplicialAdjunctionVertexEquiv_naturality v adj (e.app ⦋0⦌) F x).symm
        (simplicialAdjunctionVertexEquiv_naturality v adj (e.app ⦋0⦌) F y).symm) := by
  rw [nerveRightMappingIso_hom, nerveRightMappingIso_hom, rightMappingComparisonTranspose,
    rightMappingComparisonTranspose, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, rightMappingComparison_naturality_assoc,
    Category.assoc]
  have hx := (simplicialAdjunctionVertexEquiv_naturality v adj (e.app ⦋0⦌) F x).symm
  have hy := (simplicialAdjunctionVertexEquiv_naturality v adj (e.app ⦋0⦌) F y).symm
  have hl := homMap_comp (F := R.map (N.map F)) (G := adj.counit.app D)
    (H := adj.counit.app C ≫ F) (adj.counit.naturality F)
    (vertex_map R v (N.map F) x) (vertex_map R v (N.map F) y) rfl rfl hx hy
  have hr := homMap_comp (F := adj.counit.app C) (G := F)
    (H := adj.counit.app C ≫ F) rfl rfl rfl hx hy hx hy
  apply congrArg
  apply congrArg
  simpa only [realizedHomMap, homMap, eqToHom_refl, Category.comp_id] using hl.trans hr.symm

end Transpose

end
end LeanFormalizations.Quasicategories

namespace HigherToposTheory

open LeanFormalizations.Quasicategories RightMappingComparison
open EnrichedCategory

noncomputable section

local notation "v" =>
  (coherentRealizationObjectsIso :
    coherentRealization ⋙ RightMappingComparison.objects ≅ RightMappingComparison.vertices)
local notation "vertexOf" => vertex coherentRealization v

variable {C D : SmallSimplicialCategory.{u}}

/-- Nerve vertices are the original objects, via the actual coherent
counit on the identified vertices of the realization. -/
def coherentNerveVertexEquiv (C : SmallSimplicialCategory.{u}) : (simplicialNerveFunctor.obj C) _⦋0⦌ ≃ C :=
  simplicialAdjunctionVertexEquiv v coherentRealizationAdjunction (coherentRealizationStdSimplexIso.app ⦋0⦌) C

theorem coherentNerveVertexEquiv_apply (x : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    coherentNerveVertexEquiv C x = (coherentRealizationAdjunction.counit.app C).obj (vertexOf x) :=
  simplicialAdjunctionVertexEquiv_apply v coherentRealizationAdjunction
    (coherentRealizationStdSimplexIso.app ⦋0⦌) C x

/-- The nerve vertex identification carries an enriched functor to its actual object map. -/
theorem coherentNerveVertexEquiv_naturality (F : C ⟶ D) (x : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    coherentNerveVertexEquiv D ((simplicialNerveFunctor.map F).app (op ⦋0⦌) x) =
      F.obj (coherentNerveVertexEquiv C x) :=
  simplicialAdjunctionVertexEquiv_naturality v coherentRealizationAdjunction (coherentRealizationStdSimplexIso.app ⦋0⦌) F x

/-- On a nerve vertex the counit object is evaluation at the unique ordinal point. -/
theorem coherentNerveVertexEquiv_eval (x : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    coherentNerveVertexEquiv C x = x.obj (SimplicialThickening.mk (ULift.up 0)) := by
  let P := cosimplicialThickening.{u}.obj ⦋0⦌
  let t : (simplicialNerveFunctor.obj P) _⦋0⦌ := EnrichedFunctor.id SSet.{u} P
  have h : coherentNerveVertexEquiv C x = x.obj (coherentNerveVertexEquiv P t) :=
    coherentNerveVertexEquiv_naturality (C := P) (D := C) x t
  have hp : coherentNerveVertexEquiv P t = SimplicialThickening.mk (ULift.up 0) :=
    congrArg (fun i : Fin 1 ↦ SimplicialThickening.mk (ULift.up.{u} i))
      (Subsingleton.elim (α := Fin 1) (coherentNerveVertexEquiv P t).as.down 0)
  exact h.trans (congrArg x.obj hp)

variable (x y : (simplicialNerveFunctor.obj C) _⦋0⦌)

/-- The strict Book right mapping comparison followed by the actual coherent
counit on its Hom. -/
def coherentNerveRightMappingComposite : rightMappingRealization.obj (rightMappingSpace x y) ⟶
    (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) :=
  rightMappingComparison x y ≫ (coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)

/-- The composite uses the actual counit Hom map transported to the original nerve objects. -/
theorem coherentNerveRightMappingComposite_eq_homMap :
    coherentNerveRightMappingComposite x y = rightMappingComparison x y ≫
      homMap (coherentRealizationAdjunction.counit.app C)
        (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm := by
  let f := (coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)
  change rightMappingComparison x y ≫ f = rightMappingComparison x y ≫ (f ≫ 𝟙 _)
  exact congrArg (rightMappingComparison x y ≫ ·) (Category.comp_id f).symm

/-- The strict right mapping space of the nerve is the Q-singular complex of
the corresponding original Hom. The two marks may coincide. -/
def coherentNerveRightMappingIso :
    rightMappingSpace x y ≅ (rightMappingSingular v).obj
      (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) :=
  rightMappingSpaceIso x y ≪≫ nerveRightMappingIso v coherentRealizationAdjunction coherentRealizationStdSimplexIso
      coherentRightMapping_preserves x y

/-- The forward map is the transpose of the strict comparison followed by
the actual coherent counit. -/
theorem coherentNerveRightMappingIso_hom :
    (coherentNerveRightMappingIso x y).hom =
      coherentRightMappingAdjunction.homEquiv _ _ (coherentNerveRightMappingComposite x y) := by
  let m := (rightMappingSpaceIso x y).hom
  let f := LeanFormalizations.Quasicategories.rightMappingComparison coherentRealization v x y
  let g := (coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)
  unfold coherentNerveRightMappingComposite
  rw [rightMappingComparison_eq_shared]
  exact (coherentRightMappingAdjunction.homEquiv_naturality_left m (f ≫ g)).symm.trans
    (congrArg (coherentRightMappingAdjunction.homEquiv _ _)
      (Category.assoc (rightMappingRealization.map m) f g).symm)

/-- The isomorphism is natural under enriched functors at the two actual
marked objects. -/
theorem coherentNerveRightMappingIso_naturality (F : C ⟶ D) :
    rightMappingSpaceMap (simplicialNerveFunctor.map F) x y ≫
      (coherentNerveRightMappingIso ((simplicialNerveFunctor.map F).app (op ⦋0⦌) x)
        ((simplicialNerveFunctor.map F).app (op ⦋0⦌) y)).hom =
    (coherentNerveRightMappingIso x y).hom ≫ (rightMappingSingular v).map
      (homMap F (coherentNerveVertexEquiv_naturality F x).symm
        (coherentNerveVertexEquiv_naturality F y).symm) := by
  let x' := (simplicialNerveFunctor.map F).app (op ⦋0⦌) x
  let y' := (simplicialNerveFunctor.map F).app (op ⦋0⦌) y
  let r := rightMappingSpaceIso x y
  let r' := rightMappingSpaceIso x' y'
  let q := nerveRightMappingIso v coherentRealizationAdjunction coherentRealizationStdSimplexIso
    coherentRightMapping_preserves x y
  let q' := nerveRightMappingIso v coherentRealizationAdjunction coherentRealizationStdSimplexIso
    coherentRightMapping_preserves x' y'
  let strictMap := rightMappingSpaceMap (simplicialNerveFunctor.map F) x y
  let sharedMap := LeanFormalizations.Quasicategories.rightMappingSpaceMap (simplicialNerveFunctor.map F) x y
  let singularMap := (rightMappingSingular v).map
    (homMap F (coherentNerveVertexEquiv_naturality F x).symm (coherentNerveVertexEquiv_naturality F y).symm)
  have hStrict : strictMap ≫ r'.hom = r.hom ≫ sharedMap :=
    rightMappingSpaceIso_naturality (simplicialNerveFunctor.map F) x y
  have hSingular : sharedMap ≫ q'.hom = q.hom ≫ singularMap :=
    nerveRightMappingIso_naturality v coherentRealizationAdjunction coherentRealizationStdSimplexIso
      coherentRightMapping_preserves x y F
  change strictMap ≫ (r'.hom ≫ q'.hom) = (r.hom ≫ q.hom) ≫ singularMap
  rw [← Category.assoc strictMap r'.hom q'.hom, hStrict, Category.assoc r.hom sharedMap q'.hom,
    hSingular]
  exact (Category.assoc r.hom q.hom singularMap).symm

/-- HTT Proposition 2.2.2.13 for the actual nerve vertices of two given objects
of a small simplicial category in a common object and Hom universe. -/
@[expose] def coherentNerveRightMappingIsoOfObjects (X Y : C) :
    rightMappingSpace ((coherentNerveVertexEquiv C).symm X) ((coherentNerveVertexEquiv C).symm Y) ≅
      (rightMappingSingular v).obj (X ⟶[SSet.{u}] Y) := by
  let E := coherentNerveVertexEquiv C
  exact coherentNerveRightMappingIso (E.symm X) (E.symm Y) ≪≫
    (rightMappingSingular v).mapIso (eqToIso (by
      change (E (E.symm X) ⟶[SSet.{u}] E (E.symm Y)) = _
      rw [E.apply_symm_apply, E.apply_symm_apply]))

/-- The comparison at specified objects is the transpose after transporting
the two actual counit labels to those objects. -/
theorem coherentNerveRightMappingIsoOfObjects_hom (X Y : C) :
    (coherentNerveRightMappingIsoOfObjects X Y).hom =
      coherentRightMappingAdjunction.homEquiv _ _
        (coherentNerveRightMappingComposite ((coherentNerveVertexEquiv C).symm X)
          ((coherentNerveVertexEquiv C).symm Y) ≫
          eqToHom (by simp only [Equiv.apply_symm_apply])) := by
  unfold coherentNerveRightMappingIsoOfObjects
  rw [Iso.trans_hom, coherentNerveRightMappingIso_hom]
  exact (coherentRightMappingAdjunction.homEquiv_naturality_right _ _).symm

/-- On a Kan Hom the strict comparison followed by the coherent counit is
a geometric weak equivalence, through the actual Q-counit. -/
theorem coherentNerveRightMappingComposite_geometricWeakEquivalence
    [(coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y).KanComplex] :
    simplicialGeometricWeakEquivalences (coherentNerveRightMappingComposite x y) := by
  let i := coherentNerveRightMappingIso x y
  have h : rightMappingRealization.map i.hom ≫ coherentRightMappingAdjunction.counit.app _ =
      coherentNerveRightMappingComposite x y := by
    dsimp only [i]
    rw [coherentNerveRightMappingIso_hom]
    exact rightMappingAdjunction_map_homEquiv_counit v _
  rw [← h]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance)
    (coherentRightMappingCounit_geometricWeakEquivalence _)

/-- For a Kan Hom of a coherent nerve in a common object and Hom universe,
the actual counit map on that Hom is a geometric weak equivalence exactly
when the actual strict right mapping comparison for the same vertices is. -/
theorem coherentNerveCounit_geometricWeakEquivalence_iff_rightMappingComparison
    [(coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y).KanComplex] :
    simplicialGeometricWeakEquivalences
        ((coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)) ↔
      simplicialGeometricWeakEquivalences (rightMappingComparison x y) := by
  let f := rightMappingComparison x y
  let g := (coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)
  have h := coherentNerveRightMappingComposite_geometricWeakEquivalence x y
  change IsWeakHomotopyEquivalence (SSet.toTop.map (f ≫ g)).hom at h
  rw [SSet.toTop.map_comp, TopCat.hom_comp] at h
  change IsWeakHomotopyEquivalence (SSet.toTop.map g).hom ↔
    IsWeakHomotopyEquivalence (SSet.toTop.map f).hom
  exact ⟨fun hg => (hg.comp_left_iff _).mp h, fun hf => (hf.comp_right_iff _).mp h⟩

end
end HigherToposTheory
