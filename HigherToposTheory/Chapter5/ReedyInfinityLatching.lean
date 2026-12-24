module

public import HigherToposTheory.Chapter1.ReedyLatchingEnlargement
public import HigherToposTheory.Chapter1.ReedyStage.Square
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter1.ReedyStageExtensionEquivalence
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Latching and matching objects in an ∞-category

At a stage of a good filtration with adjoined object `J`, the latching index consists of the
distinguished right maps into `J` from other objects, and the matching index of the distinguished
left maps out of `J` to other objects. The inclusion of the latching index into the slice
`(J_{<β})_{/J}` is cofinal on nerves, and dually for the matching index
(`isCofinal_nerveMap_latchingInclusion`, `isCofinal_op_nerveMap_matchingInclusion`). A cone under
a diagram on the nerve of the slice is therefore a colimit diagram exactly when its restriction to
the latching index is one (`isColimitDiagram_latchingIndex_iff`), and dually
(`isLimitDiagram_matchingIndex_iff`). So the colimit and the limit in
[HTT Remark A.2.9.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=856) (April 9, 2017,
printed p. 838) are the latching and the matching object. This is Remark A.2.9.10, with the
corrected index conditions of `ReedyLatchingEnlargement`, for diagrams in an ∞-category.
-/

public section

open CategoryTheory Limits SSet Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ReedyCategory

variable {J : Type u} [SmallCategory J] (R : ReedyCategory J) {j : J}

/-- The inclusion of the latching index into an enlarged index is cofinal on nerves. -/
theorem isCofinal_nerveMap_latchingInclusion {S : ObjectProperty (Over j)}
    (hS : R.IsLatchingEnlargement S) : IsCofinal (nerveMap (R.latchingInclusion hS)) := by
  refine (isCofinal_nerveMap_iff _).2 fun a ↦ ?_
  obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData a.obj.hom
  exact isWeaklyContractible_nerve_of_isInitial (R.factorLatchingTriangle_isInitial hS a d)

private theorem exists_right_of_eq {Z X : J} (e : Z = j) (p : Z ⟶ X) (hp : R.right p) :
    ∃ f : j ⟶ X, R.right f := by
  subst e
  exact ⟨p, hp⟩

/-- The inclusion of the matching index into an enlarged index becomes cofinal on the opposites
of the nerves. -/
theorem isCofinal_op_nerveMap_matchingInclusion {T : ObjectProperty (Under j)}
    (hT : R.IsMatchingEnlargement T) :
    IsCofinal (SSet.opFunctor.map (nerveMap (R.matchingInclusion hT))) := by
  have h : IsCofinal (nerveMap (R.matchingInclusion hT).op) := by
    refine (isCofinal_nerveMap_iff _).2 fun a ↦ ?_
    let x := a.unop
    obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData x.obj.hom
    have hne : d.Z ≠ j := by
      intro e
      apply hT.excludes x.obj x.property
      by_cases he : d.Z = x.obj.right
      · rw [← he, e]
      · exact Relation.ReflTransGen.single
          (reedyStep_iff.2 ⟨fun h ↦ he (e.trans h), Or.inl (exists_right_of_eq R e d.p d.hp)⟩)
    let z : R.MatchingIndex j := ⟨Under.mk d.i, d.hi, hne⟩
    let g : (R.matchingInclusion hT).obj z ⟶ x := ObjectProperty.homMk (Under.homMk d.p d.fac)
    let t : StructuredArrow a (R.matchingInclusion hT).op :=
      StructuredArrow.mk (Y := Opposite.op z) g.op
    have lifts (b : StructuredArrow a (R.matchingInclusion hT).op) : ∃! k : t ⟶ b, True := by
      let w : R.MatchingIndex j := b.right.unop
      let m : (R.matchingInclusion hT).obj w ⟶ x := b.hom.unop
      have hw : w.obj.hom ≫ m.hom.right = d.i ≫ d.p := (Under.w m.hom).trans d.fac.symm
      obtain ⟨k, ⟨hk₁, hk₂⟩, hk⟩ := hasUniqueLiftingProperty_iff.mp
        ((R.factorizationSystem.left_iff _).mp w.property.1 d.p d.hp) ⟨hw.symm⟩
      let k' : w ⟶ z := ObjectProperty.homMk (Under.homMk k hk₁)
      have hk' : (R.matchingInclusion hT).map k' ≫ g = m := by
        apply ObjectProperty.hom_ext
        apply Under.UnderMorphism.ext
        exact hk₂
      refine ⟨StructuredArrow.homMk k'.op (congrArg Quiver.Hom.op hk'), trivial, fun l _ ↦ ?_⟩
      apply StructuredArrow.hom_ext
      apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext
      apply Under.UnderMorphism.ext
      refine hk _ ⟨Under.w l.right.unop.hom, ?_⟩
      exact congrArg (fun f ↦ f.unop.hom.right) (StructuredArrow.w l)
    exact isWeaklyContractible_nerve_of_isInitial (c := t)
      (IsInitial.ofUniqueHom (fun b ↦ (lifts b).choose)
        (fun b l ↦ (lifts b).choose_spec.2 l trivial))
  have e : SSet.opFunctor.map (nerveMap (R.matchingInclusion hT)) =
      (nerveOpIso _).inv ≫ nerveMap (R.matchingInclusion hT).op ≫ (nerveOpIso _).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact (isCofinal_of_isIso _).comp (h.comp (isCofinal_of_isIso _))

namespace GoodFiltration

variable {R} (F : GoodFiltration R) (β : Set.Iio F.length)

/-- The slice `(J_{<β})_{/J}` satisfies the conditions on an enlarged latching index. -/
theorem isLatchingEnlargement_incoming :
    R.IsLatchingEnlargement (fun X : Over (F.adjoined β) ↦ F.earlier β X.left) where
  contains _ hr hne :=
    (F.filtrationStage β).predecessors (reedyStep_iff.2 ⟨hne, Or.inl ⟨_, hr⟩⟩)
  excludes _ ha := (F.filtrationStage β).not_precedes_of_mem ha

/-- The slice `(J_{<β})_{J/}` satisfies the conditions on an enlarged matching index. -/
theorem isMatchingEnlargement_outgoing :
    R.IsMatchingEnlargement (fun X : Under (F.adjoined β) ↦ F.earlier β X.right) where
  contains _ hl hne :=
    (F.filtrationStage β).predecessors (reedyStep_iff.2 ⟨hne, Or.inr ⟨_, hl⟩⟩)
  excludes _ ha := (F.filtrationStage β).not_precedes_of_mem ha

/-- The inclusion of the latching index of the adjoined object into `(J_{<β})_{/J}`. -/
@[expose]
def latchingToIncoming :
    (R.latchingObjects (F.adjoined β)).FullSubcategory ⥤ F.Incoming β :=
  R.latchingInclusion (F.isLatchingEnlargement_incoming β)

/-- The inclusion of the matching index of the adjoined object into `(J_{<β})_{J/}`. -/
@[expose]
def matchingToOutgoing : R.MatchingIndex (F.adjoined β) ⥤ F.Outgoing β :=
  R.matchingInclusion (F.isMatchingEnlargement_outgoing β)

variable {C : SSet.{u}} [C.Quasicategory]

/-- A cone under a diagram on `N((J_{<β})_{/J})` is a colimit diagram exactly when its restriction
to the latching index is a colimit diagram. The two cones have the same vertex, which is then the
latching object. -/
theorem isColimitDiagram_latchingIndex_iff
    (ℓ : simplicialJoin (F.incomingNerve β) (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram (simplicialJoinBifunctor.map
      (nerveMap (F.latchingToIncoming β) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ℓ) ↔ IsColimitDiagram ℓ :=
  (R.isCofinal_nerveMap_latchingInclusion
    (F.isLatchingEnlargement_incoming β)).isColimitDiagram_reindex_iff ℓ

/-- A cone over a diagram on `N((J_{<β})_{J/})` is a limit diagram exactly when its restriction to
the matching index is a limit diagram. The two cones have the same vertex, which is then the
matching object. -/
theorem isLimitDiagram_matchingIndex_iff
    (m : simplicialJoin (Δ[0] : SSet.{u}) (F.outgoingNerve β) ⟶ C) :
    IsLimitDiagram (simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap (F.matchingToOutgoing β)) ≫ m) ↔ IsLimitDiagram m :=
  (isLimitDiagram_restrict_iff_of_op_cofinal
    (R.isCofinal_op_nerveMap_matchingInclusion (F.isMatchingEnlargement_outgoing β)) m).symm

end GoodFiltration

end HigherToposTheory.ReedyCategory
