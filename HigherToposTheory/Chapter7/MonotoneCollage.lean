module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.SmallKanExtensionSections
public import HigherToposTheory.Chapter7.LeftExactFilteredColimits
public import HigherToposTheory.Chapter7.PosetConeCofinality

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.PosetSquareFamilies
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# The collage of a monotone map and left Kan extensions of presheaves

Let `f : Q ⟶ P` be a monotone map of partially ordered sets. Its collage `MonotoneCollage f` is the
disjoint union of `Q` and `P` in which `p ≤ q` if `p ≤ f q`. Presheaves on `Q` have a left Kan
extension to the collage, and the restriction of this extension to `P` is the left Kan extension
along `f`, with the value `colim F(q)` over all `q` with `p ≤ f q` at `p`.

`exists_leftAdjoint_collage` constructs it for presheaves of spaces if every set of all `q` with
`p ≤ f q` is nonempty and directed downwards. The colimits are filtered then, and so the functor is
left exact.

There are two applications: the supremum map of the lower sets of a frame, and the monotone map
`V ↦ (x ∈ V)` from the open subsets of a space to the propositions, for which the value at `True` is
the stalk at `x`. The collage is used because the values of the extension, with their colimit cones,
are then part of one diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The collage of a monotone map `f : Q →o P`: the disjoint union of `Q` and `P`, in which `p ≤ q`
for `p` in `P` and `q` in `Q` if `p ≤ f q`. -/
inductive MonotoneCollage {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : Q →o P) : Type u
  /-- The elements of `Q`. -/
  | source (q : Q) : MonotoneCollage f
  /-- The elements of `P`. -/
  | target (p : P) : MonotoneCollage f

namespace MonotoneCollage

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : Q →o P}

/-- The relation of the collage. -/
@[expose] def Le (x y : MonotoneCollage f) : Prop :=
  match x with
  | source q => match y with
    | source q' => q ≤ q'
    | target _ => False
  | target p => match y with
    | source q => p ≤ f q
    | target p' => p ≤ p'

instance : PartialOrder (MonotoneCollage f) where
  le := Le
  le_refl x := by cases x <;> exact le_refl _
  le_trans x y z h h' := by
    cases x <;> cases y <;> cases z <;>
      first
      | exact False.elim h
      | exact False.elim h'
      | exact le_trans (α := P) h h'
      | exact le_trans (α := Q) h h'
      | exact le_trans (α := P) h (f.monotone h')
  le_antisymm x y h h' := by
    cases x <;> cases y <;>
      first
      | exact False.elim h
      | exact False.elim h'
      | exact congrArg _ (le_antisymm h h')

@[simp] theorem source_le_source {q q' : Q} :
    (source q : MonotoneCollage f) ≤ source q' ↔ q ≤ q' := Iff.rfl

@[simp] theorem target_le_target {p p' : P} :
    (target p : MonotoneCollage f) ≤ target p' ↔ p ≤ p' := Iff.rfl

@[simp] theorem target_le_source {p : P} {q : Q} :
    (target p : MonotoneCollage f) ≤ source q ↔ p ≤ f q := Iff.rfl

@[simp] theorem not_source_le_target {p : P} {q : Q} :
    ¬ (source q : MonotoneCollage f) ≤ target p := id

variable (f)

/-- The inclusion of `Q` in the collage. -/
@[expose] def sourceOrderHom : Q →o MonotoneCollage f := ⟨source, fun _ _ h ↦ h⟩

/-- The inclusion of `P` in the collage. -/
@[expose] def targetHom : P →o MonotoneCollage f := ⟨target, fun _ _ h ↦ h⟩

/-- The map from the collage to `P` which is `f` on `Q` and the identity on `P`. -/
@[expose] def collapseOrderHom : MonotoneCollage f →o P where
  toFun
    | source q => f q
    | target p => p
  monotone' x y h := by
    cases x <;> cases y <;>
      first
      | exact False.elim h
      | exact f.monotone h
      | exact h

/-- The predicate of the elements of `Q`. -/
@[expose] def IsSource (x : MonotoneCollage f) : Prop := ∃ q, source q = x

instance [Small.{v} P] [Small.{v} Q] : Small.{v} (MonotoneCollage f) :=
  small_of_surjective (f := Sum.elim (source (f := f)) target) fun x ↦ by
    cases x
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr _, rfl⟩

private def sourceIso : nerve Qᵒᵖ ≅
    (fullSubcategory (nerve (MonotoneCollage f)ᵒᵖ) (posetObjProp (IsSource f)) : SSet.{u}) :=
  nerveOpOrderIso
    { toFun q := (⟨source q, q, rfl⟩ : posetSub (IsSource f))
      invFun x := x.2.choose
      left_inv q := by
        have h := (⟨source q, q, rfl⟩ : posetSub (IsSource f)).2.choose_spec
        injection h
      right_inv x := Subtype.ext x.2.choose_spec
      map_rel_iff' := Iff.rfl } ≪≫ posetFullIso (IsSource f)

private theorem sourceIso_hom_ι : (sourceIso f).hom ≫
    (fullSubcategory (nerve (MonotoneCollage f)ᵒᵖ) (posetObjProp (IsSource f))).ι =
      nerveMap (sourceOrderHom f).monotone.functor.op := by
  rw [sourceIso, Iso.trans_hom, Category.assoc, posetFullIso_hom_ι]
  rfl

end MonotoneCollage

section Extension

open MonotoneCollage PointwiseKanExtension FunctorFilteredColimits

variable {P Q : Type (u + 1)} [PartialOrder P] [PartialOrder Q] [Small.{u} P] [Small.{u} Q]
  (f : Q →o P)

/-- **Left Kan extension to the collage.** Restriction of presheaves from the collage of `f` to `Q`
has a left adjoint `E` which is a section of the restriction. The value of `E(G)` at `p` in `P` is
the colimit of the values `G(q)` over the elements `q` with `p ≤ f q`. -/
theorem exists_leftAdjoint_sourceOrderHom {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D) :
    ∃ E : (ihom (nerve Qᵒᵖ)).obj D ⟶ (ihom (nerve (MonotoneCollage f)ᵒᵖ)).obj D,
      IsQuasicategoryLeftAdjoint E
        ((pre (nerveMap (sourceOrderHom f).monotone.functor.op)).app D) ∧
      E ≫ (pre (nerveMap (sourceOrderHom f).monotone.functor.op)).app D = 𝟙 _ ∧
      ∀ v x, IsColimitDiagram (posetCocone (IsSource f) x ≫
        (functionSpaceVertexEquiv _ D).symm (E.app (op ⦋0⦌) v)) := by
  let M := nerve (MonotoneCollage f)ᵒᵖ
  let : FunctorToTypes.Small.{u} M := small_nerve_op
  let : ((ihom (nerve Qᵒᵖ)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom M).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨L, hL, hs, hp⟩ := exists_leftKanSection (posetObjProp (IsSource f)) hD
  let i := (fullSubcategory M (posetObjProp (IsSource f))).ι
  let e : (ihom (nerve Qᵒᵖ)).obj D ≅
      (ihom (fullSubcategory M (posetObjProp (IsSource f)) : SSet.{u + 1})).obj D :=
    { hom := (pre (sourceIso f).inv).app D
      inv := (pre (sourceIso f).hom).app D
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
          MonoidalClosed.pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app] }
  have hr : (pre (nerveMap (sourceOrderHom f).monotone.functor.op)).app D =
      (pre i).app D ≫ e.inv := by
    rw [← sourceIso_hom_ι, MonoidalClosed.pre_map, NatTrans.comp_app]
  refine ⟨e.hom ≫ L, hL.of_endpointIso e (Iso.refl _) (by simp)
    (by rw [hr, Category.assoc, Iso.inv_hom_id, Category.comp_id]; exact Category.id_comp _),
    ?_, ?_⟩
  · rw [hr, Category.assoc, ← Category.assoc L]
    exact (congrArg (fun t ↦ e.hom ≫ t ≫ e.inv) hs).trans
      ((congrArg (e.hom ≫ ·) (Category.id_comp _)).trans e.hom_inv_id)
  · intro v x
    refine (isColimitDiagram_inducedCommaCone_iff_posetCocone (IsSource f) _ x).1 ?_
    have h := (hp (e.hom.app (op ⦋0⦌) v)).pointwise (posetOpVertex x)
    let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff] at h
    exact h

/-- Let `p` be an element of `P` such that the set of all `q` with `p ≤ f q` is nonempty and
directed downwards. Then the left Kan extension to the collage commutes with finite limits at `p`,
for presheaves of spaces. -/
theorem isLimitDiagram_comp_evalAtVertex_target
    {E : (ihom (nerve Qᵒᵖ)).obj spaces.{u} ⟶ (ihom (nerve (MonotoneCollage f)ᵒᵖ)).obj spaces.{u}}
    (hE : E ≫ (pre (nerveMap (sourceOrderHom f).monotone.functor.op)).app spaces.{u} = 𝟙 _)
    (hc : ∀ v x, IsColimitDiagram (posetCocone (IsSource f) x ≫
      (functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) v)))
    (p : P) (hp : ∃ q, p ≤ f q)
    (hdir : ∀ q₁ q₂, p ≤ f q₁ → p ≤ f q₂ → ∃ q, q ≤ q₁ ∧ q ≤ q₂ ∧ p ≤ f q)
    {K : SSet.{u + 1}} [K.Finite] (t : simplicialLeftCone K ⟶ (ihom (nerve Qᵒᵖ)).obj spaces.{u})
    (ht : IsLimitDiagram t) :
    IsLimitDiagram (t ≫ E ≫ evalAtVertex (posetOpVertex (target p)) spaces.{u}) := by
  let S := nerve (posetSubAbove (IsSource f) (target p))ᵒᵖ
  let γ : simplicialRightCone S ⟶ nerve (MonotoneCollage f)ᵒᵖ :=
    posetCocone (IsSource f) (target p)
  have hsmall : FunctorToTypes.Small.{u} S := small_nerve_op
  have hS : IsFiltered S := by
    refine isFiltered_nerve_op_posetSubAbove ?_ ?_
    · obtain ⟨q, hq⟩ := hp
      exact ⟨source q, hq, q, rfl⟩
    · rintro _ ⟨h₁, q₁, rfl⟩ _ ⟨h₂, q₂, rfl⟩
      obtain ⟨q, hq₁, hq₂, hq⟩ := hdir q₁ q₂ h₁ h₂
      exact ⟨source q, ⟨hq, q, rfl⟩, hq₁, hq₂⟩
  let w := t ≫ E ≫ (pre γ).app spaces.{u}
  let q := transposeFamily w
  have hq (k : (simplicialRightCone S) _⦋0⦌) :
      (functionSpaceVertexEquiv _ spaces.{u}).symm (q.app (op ⦋0⦌) k) =
        t ≫ E ≫ evalAtVertex (γ.app (op ⦋0⦌) k) spaces.{u} := by
    rw [← transposeFamily_apply, transposeFamily_twice, Category.assoc, Category.assoc,
      evalAtVertex_pre]
  obtain ⟨Λ⟩ := FunctorFilteredColimits.hasLeftExactFilteredColimits_spaces.{u} S hS
  have key := Λ.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (𝟙 (simplicialLeftCone K)) q (fun x ↦ ?_) fun k ↦ ?_
  · refine Eq.mp (congrArg IsLimitDiagram ((Category.id_comp _).trans
      ((hq (simplicialRightConeVertex S)).trans ?_))) key
    congr 3
    exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (posetCocone_inr _ _)).trans (SSet.yonedaEquiv_const _))
  · refine Eq.mpr (congrArg IsColimitDiagram (transposeFamily_apply w x)) ?_
    have h := hc (t.app (op ⦋0⦌) x) (target p)
    refine Eq.mp (congrArg IsColimitDiagram ?_) h
    apply (functionSpaceVertexEquiv _ spaces.{u}).injective
    refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
    refine (functionSpaceVertexEquiv_pre γ _).symm.trans ?_
    exact congrArg (((pre γ).app spaces.{u}).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _)
  · have h := hq (simplicialRightConeDiagram.app S |>.app (op ⦋0⦌) k)
    refine Eq.mpr (congrArg IsLimitDiagram ((Category.id_comp _).trans h)) ?_
    obtain ⟨⟨_, _, q₀, rfl⟩, rfl⟩ : ∃ y, posetOpVertex y = k :=
      ⟨(k.obj 0).unop, ComposableArrows.ext₀ rfl⟩
    have hv : γ.app (op ⦋0⦌) (simplicialRightConeDiagram.app S |>.app (op ⦋0⦌) (posetOpVertex
        ⟨source q₀, ‹_›, q₀, rfl⟩)) =
        (nerveMap (sourceOrderHom f).monotone.functor.op).app (op ⦋0⦌) (posetOpVertex q₀) :=
      (ConcreteCategory.congr_hom (congr_app (posetCocone_inl (IsSource f) (target p))
        (op ⦋0⦌)) _).trans (ComposableArrows.ext₀ rfl)
    rw [hv, ← evalAtVertex_pre, ← Category.assoc E, hE, Category.id_comp]
    exact (isLimitDiagram_functor_iff t fun a ↦
      (exists_limitDiagram_spaces _).imp fun _ h ↦ ⟨h.1, h.2.2⟩).1 ht _

omit [Small.{u} P] [Small.{u} Q] in
/-- Let `g : P →o Q` be monotone with `f (g x) ≤ x` and `g (f y) = y`. Then precomposition with `f`
is left adjoint to precomposition with `g`, on all functors. -/
theorem isQuasicategoryLeftAdjoint_pre_nerveMap_op_of_le {D : SSet.{u + 1}} [D.Quasicategory]
    (g : P →o Q) (h : ∀ x, f (g x) ≤ x) (hgf : ∀ y, g (f y) = y) :
    IsQuasicategoryLeftAdjoint ((pre (nerveMap f.monotone.functor.op)).app D)
      ((pre (nerveMap g.monotone.functor.op)).app D) := by
  let : ((ihom (nerve Qᵒᵖ)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Pᵒᵖ)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hiso (A : SSet.{u + 1}) : IsIso (fullSubcategory ((ihom A).obj D) ⊤).ι := by
    have : fullSubcategory ((ihom A).obj D) ⊤ = ⊤ := by
      ext d x
      exact iff_of_true ((mem_fullSubcategory_obj _ _).2 fun _ ↦ trivial) trivial
    rw [this]
    infer_instance
  have hadj := isQuasicategoryLeftAdjoint_fullSubcategoryPre_of_le (C := D) (S := ⊤) (T := ⊤) f g
    (fun _ _ ↦ (mem_fullSubcategory_obj_zero _ _).2 trivial)
    (fun _ _ ↦ (mem_fullSubcategory_obj_zero _ _).2 trivial) h hgf
  refine hadj.of_endpointIso (asIso (fullSubcategory _ ⊤).ι).symm
    (asIso (fullSubcategory _ ⊤).ι).symm ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.inv_comp_eq, ← Category.assoc,
      IsIso.eq_comp_inv, fullSubcategoryPre_ι]
  · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.inv_comp_eq, ← Category.assoc,
      IsIso.eq_comp_inv, fullSubcategoryPre_ι]

/-- **Left exactness of a left Kan extension.** Let `f : Q →o P` be a monotone map such that for
every `p` in `P` the set of all `q` with `p ≤ f q` is nonempty and directed downwards. Then the left
Kan extension of presheaves of spaces to the collage of `f`, restricted to `P`, is a left exact left
adjoint of the restriction along `f`. -/
theorem exists_leftAdjoint_collage (hp : ∀ p, ∃ q, p ≤ f q)
    (hdir : ∀ p q₁ q₂, p ≤ f q₁ → p ≤ f q₂ → ∃ q, q ≤ q₁ ∧ q ≤ q₂ ∧ p ≤ f q) :
    ∃ E : (ihom (nerve Qᵒᵖ)).obj spaces.{u} ⟶ (ihom (nerve (MonotoneCollage f)ᵒᵖ)).obj spaces.{u},
      IsQuasicategoryLeftAdjoint
        (E ≫ (pre (nerveMap (targetHom f).monotone.functor.op)).app spaces.{u})
        ((pre (nerveMap f.monotone.functor.op)).app spaces.{u}) ∧
      IsLeftExact (E ≫ (pre (nerveMap (targetHom f).monotone.functor.op)).app spaces.{u}) ∧
      E ≫ (pre (nerveMap (sourceOrderHom f).monotone.functor.op)).app spaces.{u} = 𝟙 _ ∧
      ∀ v x, IsColimitDiagram (posetCocone (IsSource f) x ≫
        (functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) v)) := by
  let : ((ihom (nerve Qᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨E, hE, hs, hc⟩ := exists_leftAdjoint_sourceOrderHom f
    (D := spaces.{u}) exists_colimitDiagram_spaces
  refine ⟨E, ?_, ?_, hs, hc⟩
  · have h₁ : IsQuasicategoryLeftAdjoint
        ((pre (nerveMap (targetHom f).monotone.functor.op)).app spaces.{u})
        ((pre (nerveMap (collapseOrderHom f).monotone.functor.op)).app spaces.{u}) :=
      isQuasicategoryLeftAdjoint_pre_nerveMap_op_of_le (targetHom f) (collapseOrderHom f)
        (fun x ↦ by cases x <;> exact le_refl _) fun _ ↦ rfl
    have h₂ := isQuasicategoryLeftAdjoint_comp _ _ _ _ hE h₁
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map] at h₂
    exact h₂
  · refine (isLeftExact_iff_preservesFiniteLimitDiagrams ?_ _).2 fun K _ t ht ↦
      isLimitDiagram_functor_of_pointwise _ fun a ↦ ?_
    · exact admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces
    · obtain ⟨a, rfl⟩ := nerveVertex_surjective a
      have h := isLimitDiagram_comp_evalAtVertex_target f hs hc a.unop (hp _) (hdir _) t ht
      rw [Category.assoc, Category.assoc, evalAtVertex_pre]
      refine Eq.mp (congrArg (fun x ↦ IsLimitDiagram (t ≫ E ≫ evalAtVertex x spaces.{u})) ?_) h
      exact ComposableArrows.ext₀ rfl

/-- **Left exactness of a left Kan extension.** Let `f : Q →o P` be a monotone map such that for
every `p` in `P` the set of all `q` with `p ≤ f q` is nonempty and directed downwards. Then
restriction along `f` of presheaves of spaces has a left exact left adjoint. -/
theorem exists_leftAdjoint_pre_nerveMap_op (hp : ∀ p, ∃ q, p ≤ f q)
    (hdir : ∀ p q₁ q₂, p ≤ f q₁ → p ≤ f q₂ → ∃ q, q ≤ q₁ ∧ q ≤ q₂ ∧ p ≤ f q) :
    ∃ L : (ihom (nerve Qᵒᵖ)).obj spaces.{u} ⟶ (ihom (nerve Pᵒᵖ)).obj spaces.{u},
      IsQuasicategoryLeftAdjoint L ((pre (nerveMap f.monotone.functor.op)).app spaces.{u}) ∧
        IsLeftExact L :=
  let ⟨_, h, h', _⟩ := exists_leftAdjoint_collage f hp hdir
  ⟨_, h, h'⟩

end Extension

end

end HigherToposTheory
