module

public import HigherToposTheory.Chapter6.PresheafLeftExactness
public import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import all HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import all HigherToposTheory.Chapter6.PresheafLeftExactness

/-!
# Right adjoints and algebraic universal property of presheaf ∞-categories

For any small quasicategory `A : SSet.{u}` and any ∞-topos `Y : SSet.{max (u + 1) v}`
(`IsInfinityTopos.{u, v} Y`), every functor `F : PresheafAmbient.presheaves.{u, v} A ⟶ Y`
preserving `u`-small colimits admits a right adjoint
(`exists_rightAdjoint_of_preservesSmallColimits_isInfinityTopos`). This is the adjoint functor
theorem for ∞-topoi (`IsInfinityTopos.exists_rightAdjoint`) applied to the presheaf ∞-topos
(`InfinityToposIsSemitopos.isInfinityTopos_presheaves`).

Combined with `isLeftExact_of_yoneda_isInfinityTopos` (HTT Proposition 6.1.5.2) and
`PresheafAmbient.categoricalEquivalences_yonedaRestriction` (HTT Theorem 5.1.5.6), when `D`
is a small quasicategory admitting finite limits (`AdmitsFiniteColimits D.op`), restriction
along `PresheafAmbient.yoneda.{u, v} D` yields a categorical equivalence between
`algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y` and `leftExactFunctionSpace _ Y`
(`categoricalEquivalences_algebraicYonedaRestriction`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Every `u`-small-colimit-preserving functor out of `PresheafAmbient.presheaves.{u, v} A`
into an ∞-topos `IsInfinityTopos.{u, v} Y` admits a right adjoint. -/
theorem exists_rightAdjoint_of_preservesSmallColimits_isInfinityTopos
    {A : SSet.{u}} [A.Quasicategory] {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y)
    {F : PresheafAmbient.presheaves.{u, v} A ⟶ Y}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    ∃ G : Y ⟶ PresheafAmbient.presheaves.{u, v} A, IsQuasicategoryLeftAdjoint F G :=
  (InfinityToposIsSemitopos.isInfinityTopos_presheaves.{u, v} A).exists_rightAdjoint hY hF

/-! ### Algebraic universal property of presheaf ∞-categories -/

/-- The full subcategory of left exact functors `C ⟶ D`. -/
@[expose] def leftExactFunctionSpace (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ (fun v ↦ IsLeftExact ((SSet.functionSpaceVertexEquiv C D).symm
    (SSet.HomotopyCategory.objEquiv v)))

/-- `printedYonedaEmbedding D` is left exact whenever `D` admits finite limits. -/
theorem isLeftExact_printedYonedaEmbedding {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) :
    IsLeftExact (printedYonedaEmbedding D) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hDU : AdmitsFiniteColimits ((SSet.uliftFunctor.{u + 1, u}).obj D).op :=
    admitsFiniteColimits_op_ulift hD
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hDU (printedYonedaEmbedding D)).2
    fun K _ q hq ↦ ?_
  exact isLimitDiagram_printedYoneda_of_lifted q hq

/-- `PresheafAmbient.yoneda.{u, v} D` is left exact whenever `D` admits finite limits. -/
theorem isLeftExact_yoneda {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) :
    IsLeftExact (PresheafAmbient.yoneda.{u, v} D) :=
  (isLeftExact_ulift_iff (printedYonedaEmbedding D)).2 (isLeftExact_printedYonedaEmbedding hD)

/-- Characterization of algebraic morphisms out of `PresheafAmbient.presheaves.{u, v} D`
when `D` admits finite limits and `Y` is an ∞-topos. -/
theorem isAlgebraicMorphismMap_presheaves_iff {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y) (F : PresheafAmbient.presheaves.{u, v} D ⟶ Y) :
    IsAlgebraicMorphismMap F ↔
      PresheafAmbient.PreservesSmallColimits.{u} F ∧
        IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F) := by
  constructor
  · rintro ⟨⟨G, adj⟩, hlexF⟩
    exact ⟨fun {_} _ q hq ↦ adj.isColimitDiagram_comp q hq,
      (isLeftExact_yoneda hD).comp hlexF⟩
  · rintro ⟨hcolim, hlex⟩
    exact ⟨exists_rightAdjoint_of_preservesSmallColimits_isInfinityTopos hY hcolim,
      isLeftExact_of_yoneda_isInfinityTopos hD hY hcolim hlex⟩

/-- Restriction of algebraic morphisms out of `PresheafAmbient.presheaves.{u, v} D` along
`PresheafAmbient.yoneda.{u, v} D` into left exact functors. -/
def algebraicYonedaRestriction {D : SSet.{u}} [D.Quasicategory] (hD : AdmitsFiniteColimits D.op)
    (Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y : SSet.{max (u + 1) v}) ⟶
      (leftExactFunctionSpace
        (PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)) Y :
        SSet.{max (u + 1) v}) := by
  let p := (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y).ι ≫
    (pre (PresheafAmbient.yoneda.{u, v} D)).app Y
  refine Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ p fun x ↦ ?_)
  have hx : IsAlgebraicMorphismMap (algebraicVertexFunctor x) :=
    (mem_fullSubcategory_obj_zero _ _).1 x.property
  have hval : p.app (op ⦋0⦌) x = SSet.functionSpaceVertexEquiv _ _
      (PresheafAmbient.yoneda.{u, v} D ≫ algebraicVertexFunctor x) := by
    change ((pre (PresheafAmbient.yoneda.{u, v} D)).app Y).app (op ⦋0⦌) x.val = _
    rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv _ _) x.val,
      ← functionSpaceVertexEquiv_pre]
    rfl
  change IsLeftExact ((SSet.functionSpaceVertexEquiv _ _).symm (p.app (op ⦋0⦌) x))
  rw [hval, Equiv.symm_apply_apply]
  exact (isLeftExact_yoneda hD).comp hx.2

@[reassoc (attr := simp)]
theorem algebraicYonedaRestriction_ι {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    algebraicYonedaRestriction hD Y ≫ (leftExactFunctionSpace _ Y).ι =
      (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y).ι ≫
        (pre (PresheafAmbient.yoneda.{u, v} D)).app Y :=
  Subcomplex.lift_ι _ _

/-- **Algebraic universal property of `PresheafAmbient.presheaves.{u, v} D`.**
When `D` is a small quasicategory admitting finite limits (`AdmitsFiniteColimits D.op`) and `Y`
is an ∞-topos (`IsInfinityTopos.{u, v} Y`), precomposition with `PresheafAmbient.yoneda.{u, v} D`
is a categorical equivalence from `algebraicMorphisms (presheaves D) Y` to
`leftExactFunctionSpace (U_v (U D)) Y`. -/
theorem categoricalEquivalences_algebraicYonedaRestriction {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y) :
    SSet.categoricalEquivalences (algebraicYonedaRestriction hD Y) := by
  let PD := PresheafAmbient.presheaves.{u, v} D
  let D' := PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)
  let : PD.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves D)).2 (functorSimplicialSet_quasicategory _ _)
  let : ((ihom PD).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet PD Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D').obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Alg := algebraicMorphisms PD Y
  let Col := PresheafAmbient.colimitPreservingFunctors.{u, v} D Y
  let Lex := leftExactFunctionSpace D' Y
  let : (Alg : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let : (Col : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let : (Lex : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  have hYonEq : SimplicialMap.IsCategoricalEquivalence (PresheafAmbient.yonedaRestriction.{u, v} D Y) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (PresheafAmbient.categoricalEquivalences_yonedaRestriction D
        (hY.admitsSmallColimits))
  -- Factor `Alg.ι` through `Col.ι` via `inc : Alg ⟶ Col`.
  let inc : (Alg : SSet.{max (u + 1) v}) ⟶ (Col : SSet.{max (u + 1) v}) :=
    Subcomplex.lift Alg.ι (range_le_fullSubcategory_of_vertices _ Alg.ι fun x ↦ by
      have hx := (isAlgebraicMorphismMap_presheaves_iff hD hY (algebraicVertexFunctor x)).1
        ((mem_fullSubcategory_obj_zero _ _).1 x.property)
      exact (hx.1 : PresheafAmbient.PreservesSmallColimits.{u} _))
  have hinc_ι : inc ≫ Col.ι = Alg.ι := Subcomplex.lift_ι _ _
  have hinc_ff : SimplicialMap.IsFullyFaithful inc :=
    isFullyFaithful_of_comp_right inc Col.ι
      (hinc_ι.symm ▸ isFullyFaithful_fullSubcategory_ι _) (isFullyFaithful_fullSubcategory_ι _)
  have hFactor : algebraicYonedaRestriction hD Y ≫ Lex.ι =
      inc ≫ PresheafAmbient.yonedaRestriction.{u, v} D Y := by
    rw [algebraicYonedaRestriction_ι, PresheafAmbient.yonedaRestriction, ← Category.assoc, hinc_ι]
  have hYon_ff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yonedaRestriction.{u, v} D Y) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hYonEq).1
  have hYon_es : (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, v} D Y)).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hYonEq).2
  have hFF : SimplicialMap.IsFullyFaithful (algebraicYonedaRestriction hD Y) := by
    apply isFullyFaithful_of_comp_right (algebraicYonedaRestriction hD Y) Lex.ι
    · rw [hFactor]
      exact isFullyFaithful_comp_of inc _ hinc_ff hYon_ff
    · exact isFullyFaithful_fullSubcategory_ι _
  have hES : (mapHomotopyCategory (algebraicYonedaRestriction hD Y)).EssSurj := ⟨fun z ↦ by
    induction z using HomotopyCategory.rec with
    | mk z =>
      have hz_lex : IsLeftExact ((SSet.functionSpaceVertexEquiv D' Y).symm z.val) :=
        (mem_fullSubcategory_obj_zero _ _).1 z.property
      obtain ⟨v0, ⟨e0⟩⟩ := hYon_es.mem_essImage (HomotopyCategory.mk z.val)
      induction v0 using HomotopyCategory.rec with
      | mk v0 =>
        let F : PD ⟶ Y := (SSet.functionSpaceVertexEquiv PD Y).symm v0.val
        have hF_colim : PresheafAmbient.PreservesSmallColimits.{u} F :=
          (mem_fullSubcategory_obj_zero _ _).1 v0.property
        have hRestrHom : AreHomotopic (PresheafAmbient.yoneda.{u, v} D ≫ F)
            ((SSet.functionSpaceVertexEquiv D' Y).symm z.val) := by
          have hv : (PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) v0 =
              SSet.functionSpaceVertexEquiv D' Y (PresheafAmbient.yoneda.{u, v} D ≫ F) := by
            change ((pre (PresheafAmbient.yoneda.{u, v} D)).app Y).app (op ⦋0⦌) v0.val = _
            rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv PD Y) v0.val,
              ← functionSpaceVertexEquiv_pre]
          rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
            functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
          exact ⟨eqToIso (congrArg HomotopyCategory.mk hv.symm) ≪≫ e0⟩
        have hF_lex_yon : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F) :=
          IsLeftExact.of_homotopic hz_lex hRestrHom.symm
        have hF_alg : IsAlgebraicMorphismMap F :=
          (isAlgebraicMorphismMap_presheaves_iff hD hY F).2 ⟨hF_colim, hF_lex_yon⟩
        let vAlg : (Alg : SSet.{max (u + 1) v}) _⦋0⦌ :=
          ⟨v0.val, (mem_fullSubcategory_obj_zero _ _).2 hF_alg⟩
        have hImg : (Lex.ι).app (op ⦋0⦌) ((algebraicYonedaRestriction hD Y).app (op ⦋0⦌) vAlg) =
            (PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) v0 := by
          have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) vAlg) hFactor
          have hinc_v : inc.app (op ⦋0⦌) vAlg = v0 := Subtype.ext rfl
          rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply, hinc_v] at h1
          exact h1
        obtain ⟨ffLex⟩ := (isFullyFaithful_fullSubcategory_ι (C := (ihom D').obj Y) _).ordinary
        exact ⟨HomotopyCategory.mk vAlg,
          ⟨ffLex.preimageIso (eqToIso (congrArg HomotopyCategory.mk hImg) ≪≫ e0)⟩⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFF, hES⟩)

end

end HigherToposTheory
