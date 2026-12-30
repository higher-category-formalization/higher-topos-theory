module

public import HigherToposTheory.Chapter4.HomotopyColimitRecognitionTheorem
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter2.CoherentIsomorphismGluing
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.FilteredUniverse

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter7.OpenSubsetSlices

/-!
# HTT Theorem 4.2.4.1 for a simplicial index with non-discrete Homs

The index here is a genuinely simplicial category, not an ordinary category
regarded as a discrete one. `LiftedKan` is the simplicial category of small Kan
complexes (HTT Definition 1.2.16.1), with mapping complexes lifted to the next
universe so that it is small there. Its mapping complexes are Kan complexes
(`liftedKan_hom_kanComplex`). They are not discrete: the mapping complex from the
point to the coherent isomorphism `J` has an edge whose two endpoints differ
(`exists_edge_ne`).

The diagram is the identity functor of `LiftedKan`, and the compatible family is
the unique family of maps to the point, a terminal object
(`terminalCocone`). `terminalCocone_exhibitsHomotopyColimit_iff` applies
`homotopyColimitRecognition` with `I = C = LiftedKan`: the point is a homotopy
colimit of the identity diagram in the sense of Remark A.3.3.13 exactly when the
cone on the nerve of `LiftedKan` that it determines is a colimit diagram in that
nerve.

The theorem is then used to conclude a homotopy colimit from a colimit diagram.
The diagram is the empty diagram in `LiftedKan`, indexed by the empty simplicial
category `EmptyIndex`, and the compatible family has the empty Kan complex as
its apex (`emptyCocone`). Its cone on the nerve is a colimit diagram, because the
empty Kan complex is an initial object of the nerve of `LiftedKan`
(`emptyCocone_isColimitDiagram`). By `homotopyColimitRecognition`, the empty Kan
complex is a homotopy colimit of the empty diagram
(`emptyCocone_exhibitsHomotopyColimit`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (snd lift)
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyColimitRecognition

universe u

noncomputable section

local instance : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint

local instance : (coherentIso.{u}).KanComplex := coherentIso_kanComplex

/-- The simplicial category of small Kan complexes, with mapping complexes lifted
to `SSet.{u + 1}`. It is a small simplicial category in `Type (u + 1)`. -/
abbrev LiftedKan : Type (u + 1) :=
  ForgetEnrichment SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})

/-- A Kan complex regarded as an object of `LiftedKan`. -/
abbrev LiftedKan.of (X : SSet.{u}) [X.KanComplex] : LiftedKan.{u} :=
  ForgetEnrichment.of SSet.{u + 1} (KanCat.of X)

/-- The Kan complex underlying an object of `LiftedKan`. -/
abbrev LiftedKan.kan (X : LiftedKan.{u}) : KanCat.{u} :=
  ForgetEnrichment.to SSet.{u + 1} (C := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) X

/-- A mapping complex of `LiftedKan` is the universe lift of the corresponding
mapping complex `Y^X` of Kan complexes. -/
theorem liftedKan_sHom (X Y : LiftedKan.{u}) :
    (X ⟶[SSet.{u + 1}] Y) = SSet.uliftFunctor.{u + 1, u}.obj ((ihom X.kan.obj).obj Y.kan.obj) :=
  rfl

/-- `LiftedKan` is a fibrant simplicial category. -/
instance liftedKan_hom_kanComplex (X Y : LiftedKan.{u}) : (X ⟶[SSet.{u + 1}] Y).KanComplex := by
  rw [liftedKan_sHom]
  have : Y.kan.obj.KanComplex := Y.kan.property
  infer_instance

/-- The mapping complex of Kan complexes from the point to the coherent isomorphism
has an edge with distinct endpoints. Its universe lift is a mapping complex of
`LiftedKan` (`liftedKan_sHom`), so `LiftedKan` is not a discrete simplicial
category. -/
theorem exists_edge_ne :
    ∃ e : Δ[1] ⟶ (KanCat.of (Δ[0] : SSet.{u}) ⟶[SSet.{u}] KanCat.of coherentIso.{u}),
      stdSimplex.δ 1 ≫ e ≠ stdSimplex.δ 0 ≫ e := by
  refine ⟨curry (snd _ _ ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge), fun h ↦ ?_⟩
  change stdSimplex.δ 1 ≫ curry _ = stdSimplex.δ 0 ≫ curry _ at h
  rw [← curry_natural_left, ← curry_natural_left] at h
  have h₁ := congrArg (fun f ↦ lift (𝟙 _) (𝟙 _) ≫ f) (curry_injective h)
  simp only [CartesianMonoidalCategory.whiskerLeft_snd_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
    stdSimplex.δ_comp_yonedaEquiv_symm] at h₁
  have h₂ := SSet.yonedaEquiv.symm.injective h₁
  rw [coherentIso.hom.src_eq, coherentIso.hom.tgt_eq] at h₂
  have h₃ := congrArg (fun x : ComposableArrows WalkingIso.{u} 0 ↦ x.obj 0) h₂
  cases h₃

/-- The point, as an object of `LiftedKan`. -/
abbrev point : LiftedKan.{u} := LiftedKan.of (Δ[0] : SSet.{u})

/-- Every mapping complex into the point is terminal. -/
def isTerminal_sHom_point (X : LiftedKan.{u}) : IsTerminal (X ⟶[SSet.{u + 1}] point.{u}) := by
  change IsTerminal (SSet.uliftFunctor.{u + 1, u}.obj ((ihom X.kan.obj).obj (Δ[0] : SSet.{u})))
  exact IsTerminal.isTerminalObj SSet.uliftFunctor.{u + 1, u} _
    (IsTerminal.isTerminalObj (ihom X.kan.obj) _ stdSimplex.isTerminalObj₀)

/-- The identity diagram of `LiftedKan`, with the unique maps to the point. -/
def terminalCocone : StrictEnrichedCocone (EnrichedFunctor.id SSet.{u + 1} LiftedKan.{u}) where
  pt := point
  leg X := (isTerminal_sHom_point X).from _
  compatibility X _ := (isTerminal_sHom_point X).hom_ext _ _

/-- **HTT Theorem 4.2.4.1** for the simplicial index `LiftedKan`, whose mapping
complexes are not discrete. The point is a homotopy colimit of the identity diagram
of `LiftedKan` (Remark A.3.3.13) exactly when the cone it determines on the nerve
of `LiftedKan` is a colimit diagram. -/
theorem terminalCocone_exhibitsHomotopyColimit_iff :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u + 1} LiftedKan.{u})) :=
      hasTerminal_nativePresheaves _
    terminalCocone.{u}.ExhibitsHomotopyColimit ↔ IsColimitDiagram terminalCocone.{u}.nerve :=
  homotopyColimitRecognition.{u + 1} terminalCocone liftedKan_hom_kanComplex
    liftedKan_hom_kanComplex

/-! ### The colimit condition for the empty diagram -/

/-- The enriched category with no objects. -/
@[instance_reducible] def emptyEnrichment : EnrichedCategory SSet.{u + 1} PEmpty.{u + 2} where
  Hom x _ := x.elim
  id x := x.elim
  comp x _ _ := x.elim
  id_comp x := x.elim
  comp_id x := x.elim
  assoc x := x.elim

/-- The simplicial category with no objects, in the universe of `LiftedKan`. -/
abbrev EmptyIndex : Type (u + 1) :=
  ForgetEnrichment SSet.{u + 1} (@EnrichedCat.of SSet.{u + 1} _ _ PEmpty.{u + 2} emptyEnrichment)

/-- `EmptyIndex` has no objects. -/
theorem EmptyIndex.elim (x : EmptyIndex.{u}) : False :=
  (ForgetEnrichment.to SSet.{u + 1} x).elim

/-- The empty diagram in `LiftedKan`. -/
def emptyDiagram : EnrichedFunctor SSet.{u + 1} EmptyIndex.{u} LiftedKan.{u} where
  obj x := (EmptyIndex.elim x).elim
  map x _ := (EmptyIndex.elim x).elim
  map_id x := (EmptyIndex.elim x).elim
  map_comp x _ _ := (EmptyIndex.elim x).elim

/-- The empty Kan complex, as an object of `LiftedKan`. -/
abbrev emptyKan : LiftedKan.{u} := LiftedKan.of ((SimplicialObject.const (Type u)).obj PEmpty)

/-- The empty diagram with the empty Kan complex as apex. -/
def emptyCocone : StrictEnrichedCocone emptyDiagram.{u} where
  pt := emptyKan
  leg x := (EmptyIndex.elim x).elim
  compatibility x _ := (EmptyIndex.elim x).elim

/-- The simplicial nerve of the empty simplicial category has no simplices. -/
theorem simplicialNerve_emptyIndex_elim {n : SimplexCategoryᵒᵖ}
    (s : (SimplicialNerve EmptyIndex.{u}).obj n) : False :=
  EmptyIndex.elim (simplicialNerveVertexEquiv EmptyIndex.{u}
    ((SimplicialNerve EmptyIndex.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op s))

/-- The simplicial nerve of the empty simplicial category is initial. -/
def isInitial_simplicialNerve_emptyIndex : IsInitial (SimplicialNerve EmptyIndex.{u}) :=
  IsInitial.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦ TypeCat.ofHom fun s ↦ (simplicialNerve_emptyIndex_elim s).elim
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
          (simplicialNerve_emptyIndex_elim s).elim })
    (fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
      (simplicialNerve_emptyIndex_elim s).elim)

/-- The empty Kan complex is an initial object of the simplicial nerve of `LiftedKan`. It is
initial in `spaces`, and the two nerves are isomorphic. -/
theorem isInitial_emptyKan :
    LeanFormalizations.Quasicategories.IsInitial (SimplicialNerve LiftedKan.{u})
      ((simplicialNerveVertexEquiv LiftedKan.{u}).symm emptyKan) := by
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let x := (simplicialNerveVertexEquiv LiftedKan.{u}).symm emptyKan
  have hv : simplicialNerveVertexEquiv KanCat.{u} (e.hom.app (Opposite.op ⦋0⦌) x) =
      KanCat.of ((SimplicialObject.const (Type u)).obj PEmpty) :=
    (simplicialNerveEnrichmentULiftIso_vertex KanCat.{u} x).trans (coherentNerveVertexEquiv_eval x)
  have h : LeanFormalizations.Quasicategories.IsInitial spaces.{u}
      (e.hom.app (Opposite.op ⦋0⦌) x) := by
    rw [isInitial_spaces_iff_isEmpty]
    change IsEmpty
      ((simplicialNerveVertexEquiv KanCat.{u} (e.hom.app (Opposite.op ⦋0⦌) x)).obj _⦋0⦌)
    rw [hv]
    exact inferInstanceAs (IsEmpty PEmpty)
  have h' := LeanFormalizations.Quasicategories.IsFinal.map_iso h (SSet.opFunctor.mapIso e.symm)
  change LeanFormalizations.Quasicategories.IsInitial _
    ((e.hom ≫ e.inv).app (Opposite.op ⦋0⦌) x) at h'
  rwa [e.hom_inv_id] at h'

/-- The cocone nerve of the empty diagram is a colimit diagram in the nerve of `LiftedKan`. -/
theorem emptyCocone_isColimitDiagram : IsColimitDiagram emptyCocone.{u}.nerve := by
  refine (isColimitDiagram_iff_isInitial_of_isInitial isInitial_simplicialNerve_emptyIndex _).2 ?_
  have h : SSet.yonedaEquiv
      (simplicialJoinInr (SimplicialNerve EmptyIndex.{u}) (Δ[0] : SSet.{u + 1}) ≫
        emptyCocone.{u}.nerve) =
      (simplicialNerveVertexEquiv LiftedKan.{u}).symm emptyKan :=
    (congrArg SSet.yonedaEquiv emptyCocone.{u}.nerve_apex).trans (Equiv.apply_symm_apply _ _)
  exact Eq.mpr (congrArg (LeanFormalizations.Quasicategories.IsInitial _) h) isInitial_emptyKan

/-- **HTT Theorem 4.2.4.1**, used from the colimit side: the empty Kan complex is a homotopy
colimit of the empty diagram in `LiftedKan` (Remark A.3.3.13). -/
theorem emptyCocone_exhibitsHomotopyColimit :
    letI : HasTerminal
        (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u + 1} EmptyIndex.{u})) :=
      hasTerminal_nativePresheaves _
    emptyCocone.{u}.ExhibitsHomotopyColimit :=
  (homotopyColimitRecognition.{u + 1} emptyCocone (fun x _ ↦ (EmptyIndex.elim x).elim)
    liftedKan_hom_kanComplex).2 emptyCocone_isColimitDiagram

end

end HigherToposTheory.Examples.HomotopyColimitRecognition
