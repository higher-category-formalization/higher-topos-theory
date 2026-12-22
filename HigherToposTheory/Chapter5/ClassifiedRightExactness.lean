module

public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
public import HigherToposTheory.Chapter3.UniversalRightFibrationFinality
public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.DiagonalCofinal
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.RightExactColimits
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Right exactness and the classified right fibration

[HTT Remark 5.3.2.11, printed p. 393](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411).

A functor `F : C ⟶ spaces.op` classifies the right fibration `C' ⟶ C` pulled back from the
universal right fibration.

* If `F` is `κ`-right exact, then `C'` is `κ`-filtered, since the total space of the universal
  right fibration has a final object (`IsKappaRightExact.isKappaFiltered_classified`).
* If `C'` is `κ`-filtered, then `F` preserves every `κ`-small colimit that exists in `C`
  (`isColimitDiagram_comp_of_isKappaFiltered_classified`). Hence `F` is `κ`-right exact when `C`
  admits `κ`-small colimits (`isKappaRightExact_iff_isKappaFiltered_classified`).
* In general `C'` can be `κ`-filtered while `F` is not `κ`-right exact
  (`exists_isKappaFiltered_not_isKappaRightExact_classifier`). A `κ`-right exact functor to
  `spaces.op` has a `κ`-filtered source, because `spaces.op` has a final object. A functor
  represented by an object `a` classifies `C_{/a} ⟶ C`, whose total space has a final object.
  So any `C` with an object that is not `κ`-filtered gives an example, such as the discrete
  category on two points.

Two citations in the printed argument for the second item are off. Preservation of colimits is
Corollary 5.3.5.4, not Proposition 5.3.5.3, and right exactness then follows from
Proposition 5.3.2.9, not Proposition 5.3.2.5.

The proof of preservation here does not use the ind-category of Corollary 5.3.5.4. For a colimit
cone `K ▷ ⟶ C`, a lifting problem against the restriction of sections of `C' ⟶ C` along
`K ⟶ K ▷` has a `κ`-small domain. Its map to `C'` extends to a cone with some apex `z`, and the
problem is then solved in `C'_{/z}`, which is equivalent to `C_{/z}`.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-- A simplicial subset of a `κ`-small simplicial set is `κ`-small. -/
private theorem hasCardinalLT_nonDegenerate_of_mono {P W : SSet.{u}} (j : P ⟶ W) [Mono j]
    {κ : Cardinal.{v}} (hW : HasCardinalLT W.N κ) : HasCardinalLT P.N κ := by
  apply hW.of_injective (fun s : P.N ↦ SSet.N.mk (j.app _ s.simplex)
    ((SSet.nonDegenerate_iff_of_mono j _).2 s.nonDegenerate))
  intro x y h
  obtain ⟨n, x, hx, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, hy, rfl⟩ := y.mk_surjective
  have h' := (SSet.N.ext_iff _ _).1 h
  obtain rfl : n = m := SSet.S.dim_eq_of_mk_eq h'
  exact (SSet.N.ext_iff _ _).2 ((SSet.S.ext_iff _ _).2
    (injective_of_mono (j.app _) ((SSet.S.ext_iff _ _).1 h')))

/-- Extension of a lift through a right fibration `p : X ⟶ Y`, pulled back along `F : C ⟶ Y`
to a `κ`-filtered total space, along a monomorphism `j : P ⟶ W` over `C` with `κ`-small source,
when lifts into the point slices of `C` extend along `j`. -/
private theorem exists_lift_of_isKappaFiltered_pullback {C X Y P W : SSet.{u}}
    {κ : Cardinal.{v}} {p : X ⟶ Y} (hp : IsRightFibration p) (F : C ⟶ Y)
    (hE : IsKappaFiltered (pullback F p) κ) (j : P ⟶ W) [Mono j] (hP : HasCardinalLT P.N κ)
    (w : W ⟶ C)
    (hw : ∀ (y : C _⦋0⦌) (a : P ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ C)),
      a ≫ simplicialOvercategoryProjection _ = j ≫ w →
      ∃ b : W ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ C),
        j ≫ b = a ∧ b ≫ simplicialOvercategoryProjection _ = w)
    (e : P ⟶ X) (he : e ≫ p = j ≫ w ≫ F) :
    ∃ l : W ⟶ X, j ≫ l = e ∧ l ≫ p = w ≫ F := by
  let q := pullback.fst F p
  have hq : IsRightFibration q := by
    rw [isRightFibration_iff_rightFibrations] at hp ⊢
    exact rightFibrations.of_isPullback (IsPullback.of_hasPullback F p).flip hp
  let e' : P ⟶ pullback F p := pullback.lift (j ≫ w) e (by rw [he, Category.assoc])
  obtain ⟨g, hg⟩ := hE.2.2 hP e'
  let z : (Δ[0] : SSet.{u}) ⟶ pullback F p := simplicialJoinInr P Δ[0] ≫ g
  let s := (simplicialOvercategoryHomEquiv z P).symm ⟨g, rfl⟩
  have hs : s ≫ simplicialOvercategoryProjection z = e' := by
    rw [simplicialOvercategoryProjection_homEquiv]
    unfold s
    rw [Equiv.apply_symm_apply]
    exact hg
  obtain ⟨y, hy⟩ : ∃ y : C _⦋0⦌, z ≫ q = SSet.const y :=
    ⟨SSet.yonedaEquiv (z ≫ q), by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  have hw' : ∀ a : P ⟶ simplicialOvercategory (z ≫ q),
      a ≫ simplicialOvercategoryProjection _ = j ≫ w →
      ∃ b : W ⟶ simplicialOvercategory (z ≫ q),
        j ≫ b = a ∧ b ≫ simplicialOvercategoryProjection _ = w := by
    rw [hy]
    exact hw y
  obtain ⟨b, hb, hbw⟩ := hw' (s ≫ simplicialOvercategoryPostcomp z q) (by
    rw [Category.assoc, simplicialOvercategoryPostcomp_projection, ← Category.assoc, hs]
    exact pullback.lift_fst _ _ _)
  have ht := trivialKanFibrations_pointOvercategoryPostcomp hq z
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  let sq : CommSq s j (simplicialOvercategoryPostcomp z q) b := ⟨hb.symm⟩
  obtain ⟨l⟩ := ((ht j (monomorphisms.infer_property j)).sq_hasLift sq).exists_lift
  have hl : (l.l ≫ simplicialOvercategoryProjection z) ≫ q = w := by
    rw [Category.assoc, ← simplicialOvercategoryPostcomp_projection, ← Category.assoc,
      l.fac_right, hbw]
  refine ⟨(l.l ≫ simplicialOvercategoryProjection z) ≫ pullback.snd F p, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, l.fac_left, hs]
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hl]

/-- A map into the section space of the point slices extends as a square lift. -/
private theorem rlp_sectionSpaceRestriction {A B X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) (i : A ⟶ B) [Mono i] (b : B ⟶ Y)
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b)) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p b) := by
  let : (sectionSpace p (i ≫ b)).KanComplex := kanComplex_sectionSpace_right hp _
  apply rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _ _ h
  obtain ⟨_, -, -, hpb⟩ := isPullback_sectionSpaceRestriction i p b
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p)
  exact rightFibrations.of_isPullback hpb (rightFibrations_internalHomComparison hp _)

/-- Let the pullback of a right fibration `p : X ⟶ Y` along `F : C ⟶ Y` be `κ`-filtered, and
let `i : A ⟶ B` be a monomorphism of `κ`-small shapes. If restriction along `i` of sections
over `b : B ⟶ C` is an equivalence for every point slice of `C`, then it is an equivalence for
sections of `p` over `b ≫ F`. -/
theorem sectionSpaceRestriction_inverse_of_isKappaFiltered_pullback {A B C X Y : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{v}} {p : X ⟶ Y} (hp : IsRightFibration p) (F : C ⟶ Y)
    (hE : IsKappaFiltered (pullback F p) κ) (i : A ⟶ B) [Mono i] (hB : HasCardinalLT B.N κ)
    (b : B ⟶ C)
    (hb : ∀ y : C _⦋0⦌, HasSimplicialHomotopyInverse (sectionSpaceRestriction i
      (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) b)) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p (b ≫ F)) := by
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro a c sq
  let k := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i k
  let j : po.pt ⟶ B ⊗ Δ[n] := po.ι
  have hj₁ : po.inl ≫ j = B ◁ k := po.inl_ι
  have hj₂ : po.inr ≫ j = i ▷ Δ[n] := po.inr_ι
  have : Mono j := mono_pushoutProduct po
  have hκ := hE.2.1
  have hP : HasCardinalLT (po.pt).N κ :=
    hasCardinalLT_nonDegenerate_of_mono j
      (diagonalCofinal_hasCardinalLT_nonDegenerate_tensor hκ hB
        (hasCardinalLT_of_finite _ κ hκ.aleph0_le))
  have glue {Z S : SSet.{u}} (r : Z ⟶ S) (d : B ⟶ S) (a : (∂Δ[n] : SSet.{u}) ⟶ sectionSpace r d)
      (c : (Δ[n] : SSet.{u}) ⟶ sectionSpace r (i ≫ d))
      (h : a ≫ sectionSpaceRestriction i r d = k ≫ c) :
      ∃ e : po.pt ⟶ Z, po.inl ≫ e = (sectionSpaceHomEquiv r d _ a).val ∧
        po.inr ≫ e = (sectionSpaceHomEquiv r (i ≫ d) _ c).val ∧ e ≫ r = j ≫ fst B Δ[n] ≫ d := by
    let a' := sectionSpaceHomEquiv r d _ a
    let c' := sectionSpaceHomEquiv r (i ≫ d) _ c
    have hw : i ▷ (∂Δ[n] : SSet.{u}) ≫ a'.val = A ◁ k ≫ c'.val := by
      rw [← sectionSpaceHomEquiv_comp_restriction, ← sectionSpaceHomEquiv_comp_parameter, h]
    refine ⟨po.isPushout.desc a'.val c'.val hw, po.isPushout.inl_desc _ _ _,
      po.isPushout.inr_desc _ _ _, ?_⟩
    apply po.isPushout.hom_ext
    · rw [← Category.assoc, po.isPushout.inl_desc, a'.property, ← Category.assoc, hj₁]
      simp
    · rw [← Category.assoc, po.isPushout.inr_desc, c'.property, ← Category.assoc po.inr j, hj₂]
      simp
  have unglue {Z S : SSet.{u}} (r : Z ⟶ S) (d : B ⟶ S) (e : po.pt ⟶ Z)
      (he : e ≫ r = j ≫ fst B Δ[n] ≫ d) :
      ∃ (a : (∂Δ[n] : SSet.{u}) ⟶ sectionSpace r d)
        (c : (Δ[n] : SSet.{u}) ⟶ sectionSpace r (i ≫ d)),
      a ≫ sectionSpaceRestriction i r d = k ≫ c ∧
      po.inl ≫ e = (sectionSpaceHomEquiv r d _ a).val ∧
        po.inr ≫ e = (sectionSpaceHomEquiv r (i ≫ d) _ c).val := by
    have h₁ : (po.inl ≫ e) ≫ r = fst B (∂Δ[n] : SSet.{u}) ≫ d := by
      rw [Category.assoc, he, ← Category.assoc, hj₁]
      simp
    have h₂ : (po.inr ≫ e) ≫ r = fst A Δ[n] ≫ i ≫ d := by
      rw [Category.assoc, he, ← Category.assoc, hj₂]
      simp
    refine ⟨(sectionSpaceHomEquiv r d _).symm ⟨_, h₁⟩,
      (sectionSpaceHomEquiv r (i ≫ d) _).symm ⟨_, h₂⟩, ?_, ?_, ?_⟩
    · apply (sectionSpaceHomEquiv r (i ≫ d) _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_parameter,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ e) po.isPushout.w
    · rw [Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]
  obtain ⟨e, he₁, he₂, he⟩ := glue p (b ≫ F) a c sq.w
  obtain ⟨l, hl, hlp⟩ := exists_lift_of_isKappaFiltered_pullback hp F hE j hP (fst B Δ[n] ≫ b)
    (fun y a' ha' ↦ by
      obtain ⟨a₁, c₁, h₁, ha₁, hc₁⟩ := unglue _ b a' ha'
      have hy := rlp_sectionSpaceRestriction ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)) i b (hb y)
      let sq' : CommSq a₁ k _ c₁ := ⟨h₁⟩
      obtain ⟨m⟩ := ((hy k (monomorphisms.infer_property k)).sq_hasLift sq').exists_lift
      refine ⟨(sectionSpaceHomEquiv _ b _ m.l).val, ?_, (sectionSpaceHomEquiv _ b _ m.l).property⟩
      apply po.isPushout.hom_ext
      · rw [← Category.assoc, hj₁, ← sectionSpaceHomEquiv_comp_parameter, m.fac_left, ha₁]
      · rw [← Category.assoc, hj₂, ← sectionSpaceHomEquiv_comp_restriction, m.fac_right, hc₁])
    e (by rw [he, Category.assoc])
  let t := (sectionSpaceHomEquiv p (b ≫ F) Δ[n]).symm ⟨l, by rw [hlp, Category.assoc]⟩
  have ht : (sectionSpaceHomEquiv p (b ≫ F) Δ[n] t).val = l := by
    unfold t
    rw [Equiv.apply_symm_apply]
  refine ⟨⟨t, ?_, ?_⟩⟩
  · apply (sectionSpaceHomEquiv p (b ≫ F) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, ht, ← he₁, ← hl, ← hj₁, Category.assoc]
  · apply (sectionSpaceHomEquiv p (i ≫ b ≫ F) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, ht, ← he₂, ← hl, ← hj₂, Category.assoc]

/-- Restriction of sections is invariant under an isomorphism of maps of shapes. -/
private theorem geometric_sectionSpaceRestriction_iff_of_shapeSquare {E S A A' B B' : SSet.{u}}
    (p : E ⟶ S) (b : B ⟶ S) (i : A ⟶ B) (i' : A' ⟶ B') (a : A' ≅ A) (e : B' ≅ B)
    (h : i' ≫ e.hom = a.hom ≫ i) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i' p (e.hom ≫ b)) := by
  rw [← geometric_sectionSpaceRestriction_iff_of_shapeIso, h,
    ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (sectionSpaceDiagramIso p (i ≫ b) a).hom]
  have hc : sectionSpaceRestriction i p b ≫ (sectionSpaceDiagramIso p (i ≫ b) a).hom =
      sectionSpaceRestrictTo p (a.hom ≫ i) (Category.assoc _ _ _) := by
    exact sectionSpaceRestrictTo_comp p i a.hom rfl rfl
  rw [hc, sectionSpaceRestrictTo_eq,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

/-- The universal right fibration is the opposite of the projection of pointed spaces. -/
def universalRightFibrationOppositeIso :
    universalRightFibration.{u} ≅ Over.mk (SSet.opFunctor.map pointedSpacesProjection.{u}) :=
  coherentPointedRightUnstraighteningIso (𝟙 spaces.{u}.op) ≪≫
    Over.isoMk (asIso (pullback.fst _ _)) (by
      change pullback.fst _ _ ≫ SSet.opFunctor.map pointedSpacesProjection.{u} = pullback.snd _ _
      rw [pullback.condition, Category.comp_id])

/-- If the right fibration classified by `F : C ⟶ spaces.op` has `κ`-filtered total space, then
`F` carries every `κ`-small colimit cone of `C` to a colimit cone. -/
theorem isColimitDiagram_comp_of_isKappaFiltered_classified {C K : SSet.{u + 1}}
    [C.Quasicategory] {κ : Cardinal.{v}} (F : C ⟶ spaces.{u}.op)
    (hE : IsKappaFiltered (pullback F universalRightFibration.{u}.hom) κ)
    (hK : HasCardinalLT K.N κ) {c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ C}
    (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ F) := by
  let O := SSet.opFunctor.{u + 1}
  let P := pointedSpacesProjection.{u}
  let S := spaces.{u}
  let ι := SSet.opFunctorCompOpFunctorIso.{u + 1}
  let : S.op.Quasicategory := quasicategory_op
  let : S.op.op.Quasicategory := quasicategory_op
  let v : S.op.op ⟶ S := (ι.app S).hom
  have hv : categoricalEquivalences v := categoricalEquivalences.of_isIso (ι.app S).hom
  let U := universalRightFibrationOppositeIso.{u}
  have hP : IsRightFibration (O.map P) := (isRightFibration_iff_rightFibrations _).2
    ((leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection)
  have hE' : IsKappaFiltered (pullback F (O.map P)) κ := by
    refine (isKappaFiltered_iff_of_iso (asIso (pullback.map F universalRightFibration.hom F
      (O.map P) (𝟙 _) U.hom.left (𝟙 _) (by simp) ?_)) κ).1 hE
    rw [Category.comp_id]
    exact (Over.w U.hom).symm
  let i := simplicialJoinInl K (Δ[0] : SSet.{u + 1})
  have hκ := hE.2.1
  have hB : HasCardinalLT (simplicialJoin K (Δ[0] : SSet.{u + 1})).N κ :=
    IsKappaSmall.join hκ.aleph0_le hK (hasCardinalLT_of_finite _ κ hκ.aleph0_le)
  have : Mono i := LeanFormalizations.Quasicategories.mono_inl K Δ[0]
  have h := sectionSpaceRestriction_inverse_of_isKappaFiltered_pullback hP F hE' i hB c
    ((isColimitDiagram_iff_representableSectionRestriction c).1 hc)
  rw [isColimitDiagram_iff_isLimitDiagram_opposite,
    ← isLimitDiagram_comp_iff_of_categoricalEquivalences hv]
  let r : simplicialLeftCone K.op ⟶ S := oppositeCoconeDiagram (c ≫ F) ≫ (ι.app S).hom
  let j := simplicialLeftConeDiagram.app K.op
  apply (isLimitDiagram_iff_pointedSectionRestriction r).2
  let : (sectionSpace P r).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection r
  let : (sectionSpace P (j ≫ r)).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection _
  apply (hasSimplicialHomotopyInverse_iff_geometric _).2
  rw [geometric_sectionSpaceRestriction_iff_op]
  let e : (simplicialLeftCone K.op).op ≅ simplicialJoin K (Δ[0] : SSet.{u + 1}) :=
    O.mapIso (oppositeUnderJoinSimplexIso K ⦋0⦌).symm ≪≫ ι.app _
  have hr : O.map r = e.hom ≫ c ≫ F := by
    have hn := ι.hom.naturality (c ≫ F)
    change O.map (O.map (c ≫ F)) ≫ ι.hom.app S.op = ι.hom.app _ ≫ c ≫ F at hn
    have h₁ : O.map r = O.map (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫
        O.map (O.map (c ≫ F)) ≫ ι.hom.app S.op := by
      change O.map (((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ O.map (c ≫ F)) ≫ ι.hom.app S) = _
      rw [O.map_comp, O.map_comp, Category.assoc]
      rfl
    exact h₁.trans ((congrArg (O.map (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ ·) hn).trans
      (Category.assoc _ _ _).symm)
  have hj : O.map j ≫ e.hom = (ι.app K).hom ≫ i := by
    have hf := oppositeUnderJoinSimplexIso_fixed K ⦋0⦌
    rw [← Iso.eq_comp_inv] at hf
    have hn := ι.hom.naturality i
    change O.map (O.map i) ≫ ι.hom.app _ = ι.hom.app _ ≫ i at hn
    have h₂ : O.map j ≫ O.map (oppositeUnderJoinSimplexIso K ⦋0⦌).inv = O.map (O.map i) :=
      (O.map_comp _ _).symm.trans (congrArg O.map hf.symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι.hom.app _) h₂).trans hn)
  rw [hr]
  exact (geometric_sectionSpaceRestriction_iff_of_shapeSquare (O.map P) (c ≫ F) i (O.map j)
    (ι.app K) e hj).1 (simplicialGeometricWeakEquivalences_of_homotopyInverse h)

/-- **HTT Remark 5.3.2.11, first assertion.** The right fibration classified by a `κ`-right
exact functor `F : C ⟶ spaces.op` has `κ`-filtered total space, since the universal right
fibration has a final object. -/
theorem IsKappaRightExact.isKappaFiltered_classified {C : SSet.{u + 1}} {κ : Cardinal.{v}}
    {F : C ⟶ spaces.{u}.op} (hF : IsKappaRightExact F κ) :
    IsKappaFiltered (pullback F universalRightFibration.{u}.hom) κ := by
  let := quasicategory_universalRightFibration.{u}
  exact hF.2.2.2 _
    ((isRightFibration_iff_rightFibrations _).2 rightFibrations_universalRightFibration)
    (isKappaFiltered_of_isFinal hF.2.2.1 _ isFinal_universalRightFibrationPoint)

/-- **HTT Remark 5.3.2.11, second assertion.** If `C` admits `κ`-small colimits, then
`F : C ⟶ spaces.op` is `κ`-right exact precisely when the right fibration it classifies has
`κ`-filtered total space. -/
theorem isKappaRightExact_iff_isKappaFiltered_classified {C : SSet.{u + 1}} {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (F : C ⟶ spaces.{u}.op) :
    IsKappaRightExact F κ ↔
      IsKappaFiltered (pullback F universalRightFibration.{u}.hom) κ := by
  refine ⟨fun hF ↦ hF.isKappaFiltered_classified, fun hE ↦ ?_⟩
  let := hC.quasicategory
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  apply isKappaRightExact_of_preservesKappaSmallColimits hC.isRegular
    (fun {K} hK p ↦ hC.exists_colimit (K := K) hK p)
  intro K hK p c hc
  apply (isInfinityColimit_iff_isColimitDiagram (p ≫ F) _).2
  rw [simplicialUndercategoryVertexEquiv_postcomp]
  exact isColimitDiagram_comp_of_isKappaFiltered_classified F hE hK
    ((isInfinityColimit_iff_isColimitDiagram p c).1 hc)

/-- If the target of a `κ`-right exact functor has a final object, then its source is
`κ`-filtered. -/
theorem IsKappaRightExact.isKappaFiltered_source_of_isFinal {A B : SSet.{u}} {κ : Cardinal.{v}}
    {F : A ⟶ B} (hF : IsKappaRightExact F κ) (y : B _⦋0⦌) (hy : IsFinal B y) :
    IsKappaFiltered A κ := by
  let := hF.2.1
  exact (isKappaFiltered_iff_of_iso (asIso (pullback.fst F (𝟙 B))) κ).1
    (hF.2.2.2 (𝟙 B) ((isRightFibration_iff_rightFibrations _).2 (rightFibrations.id_mem B))
      (isKappaFiltered_of_isFinal hF.2.2.1 y hy))

/-- The opposite of the quasicategory of spaces has a final object, the empty space. -/
theorem exists_isFinal_spaces_op : ∃ y : spaces.{u}.op _⦋0⦌, IsFinal spaces.{u}.op y := by
  let K : SSet.{u + 1} := (∂Δ[0] : SSet.{u + 1})
  have hK : Limits.IsInitial K :=
    (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 1}))).ofIso
      (Subcomplex.eqToIso SSet.boundary_zero.symm)
  have : FunctorToTypes.Small.{u} K := fun d ↦ by
    have : IsEmpty (K.obj d) := by
      change IsEmpty ((∂Δ[0] : (Δ[0] : SSet.{u + 1}).Subcomplex).obj d)
      rw [SSet.boundary_zero]
      exact inferInstanceAs (IsEmpty (∅ : Set _))
    exact small_of_injective (f := fun _ : K.obj d ↦ PUnit.unit) fun x _ _ ↦ isEmptyElim x
  obtain ⟨q, -, hq⟩ := exists_colimitDiagram_spaces (K := K) (hK.to _)
  exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial hK q).1 hq⟩

/-- A `κ`-right exact functor to the opposite of spaces has a `κ`-filtered source. -/
theorem IsKappaRightExact.isKappaFiltered_source_of_spaces {C : SSet.{u + 1}} {κ : Cardinal.{v}}
    {F : C ⟶ spaces.{u}.op} (hF : IsKappaRightExact F κ) : IsKappaFiltered C κ :=
  hF.isKappaFiltered_source_of_isFinal _ exists_isFinal_spaces_op.choose_spec

private theorem quasicategory_of_isRightFibration {E C : SSet.{u}} [C.Quasicategory] {p : E ⟶ C}
    (hp : IsRightFibration p) : E.Quasicategory := by
  let : InnerFibration p := ⟨by
    rintro _ _ _ @⟨n, i, hi, _⟩
    exact hp (n + 1) i hi⟩
  exact quasicategory_of_innerFibration p

section Classifier

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private abbrev doubleOp (C : SSet.{u}) : (L.obj C.op).op ≅ L.obj C :=
  L.mapIso (SSet.opFunctorCompOpFunctorIso.app C)

/-- The functor to the opposite of spaces classifying a right fibration `p : E ⟶ C` of small
simplicial sets. -/
def rightFibrationClassifier {E C : SSet.{u}} (p : E ⟶ C) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}.op :=
  (L.mapIso (SSet.opFunctorCompOpFunctorIso.app C)).inv ≫
    SSet.opFunctor.map (smallLeftFibrationDiagram (SSet.opFunctor.map p))

/-- **HTT Corollary 3.3.2.8 for right fibrations.** A right fibration `p : E ⟶ C` of
quasicategories is equivalent over `C` to the pullback of the universal right fibration along
its classifying functor. -/
theorem exists_equivalence_rightFibrationClassifier {E C : SSet.{u}} [C.Quasicategory] (p : E ⟶ C)
    (hp : IsRightFibration p) :
    ∃ f : (SSet.uliftFunctor.{u + 1, u}).obj E ⟶
        pullback (rightFibrationClassifier p) universalRightFibration.{u}.hom,
      categoricalEquivalences f ∧
        f ≫ pullback.fst _ _ = (SSet.uliftFunctor.{u + 1, u}).map p := by
  let O' := SSet.opFunctor.{u}
  let O := SSet.opFunctor.{u + 1}
  let P := pointedSpacesProjection.{u}
  let d := smallLeftFibrationDiagram (O'.map p)
  let U := universalRightFibrationOppositeIso.{u}
  let g := smallLeftFibrationComparison (O'.map p)
  have hp' : leftFibrations (O'.map p) :=
    (rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations p).1 hp)
  have hg := smallLeftFibrationComparison_covariantHEquivalence (O'.map p) hp'
  have hl : leftFibrations (L.map (O'.map p)) := (leftFibrations_iff_op_rightFibrations _).2
    (rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations _).1 hp'))
  have hr := leftFibrations.of_isPullback (IsPullback.of_hasPullback P d)
    leftFibrations_pointedSpacesProjection
  have hg' : categoricalEquivalences g.left :=
    categoricalEquivalences_of_leftFibrations_of_vertexFibers g hl hr fun v ↦
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        ((covariantHEquivalences_iff_geometric_vertexFibres g hl hr).1 hg v)
  have : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have sq : IsPullback (O.map (pullback.snd P d) ≫ (doubleOp C).hom)
      (O.map (pullback.fst P d) ≫ U.inv.left) (rightFibrationClassifier p)
      universalRightFibration.{u}.hom := by
    refine ((IsPullback.of_hasPullback P d).map O).flip.of_iso (Iso.refl _) (doubleOp C)
      ((Over.forget _).mapIso U.symm) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · change O.map d ≫ 𝟙 _ = (doubleOp C).hom ≫ (doubleOp C).inv ≫ O.map d
      rw [Category.comp_id, Iso.hom_inv_id_assoc]
    · change O.map P ≫ 𝟙 _ = U.inv.left ≫ universalRightFibration.hom
      rw [Category.comp_id]
      exact (Over.w U.inv).symm
  let f := (doubleOp E).inv ≫ O.map g.left ≫ sq.isoPullback.hom
  refine ⟨f, ?_, ?_⟩
  · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_op_iff _).2 hg')
        (categoricalEquivalences.of_isIso _))
  · have hw : O.map g.left ≫ O.map (pullback.snd P d) = O.map (L.map (O'.map p)) := by
      rw [← O.map_comp]
      exact congrArg O.map (smallLeftFibrationComparison_over (O'.map p))
    have hn : (doubleOp E).hom ≫ L.map p = O.map (L.map (O'.map p)) ≫ (doubleOp C).hom := by
      change L.map _ ≫ L.map p = L.map (O'.map (O'.map p)) ≫ L.map _
      rw [← L.map_comp, ← L.map_comp]
      exact congrArg L.map (SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm
    change ((doubleOp E).inv ≫ O.map g.left ≫ sq.isoPullback.hom) ≫ pullback.fst _ _ = _
    rw [Category.assoc, Category.assoc, sq.isoPullback_hom_fst, ← Category.assoc (O.map g.left),
      hw, ← hn, Iso.inv_hom_id_assoc]

/-- The classified total space of a right fibration `p : E ⟶ C` is `κ`-filtered exactly when `E`
is. -/
theorem isKappaFiltered_rightFibrationClassifier_iff {E C : SSet.{u}} [C.Quasicategory]
    (p : E ⟶ C) (hp : IsRightFibration p) (κ : Cardinal.{v}) :
    IsKappaFiltered (pullback (rightFibrationClassifier p) universalRightFibration.{u}.hom) κ ↔
      IsKappaFiltered E κ := by
  have hE : IsKappaFiltered (L.obj E) κ ↔ IsKappaFiltered E κ :=
    (isKappaFiltered_iff_shared _ κ).trans
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff E κ).trans
        (isKappaFiltered_iff_shared E κ).symm)
  obtain ⟨f, hf, -⟩ := exists_equivalence_rightFibrationClassifier p hp
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj E).Quasicategory := (quasicategory_ulift_iff E).2
    (quasicategory_of_isRightFibration hp)
  have : (pullback (rightFibrationClassifier p) universalRightFibration.{u}.hom).Quasicategory :=
    quasicategory_of_isRightFibration ((isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
        rightFibrations_universalRightFibration))
  rw [← hE, isKappaFiltered_iff_of_categoricalEquivalence hf]

/-- Let `a` be an object of a small quasicategory `C` that is not `κ`-filtered. The functor
classifying `C_{/a} ⟶ C`, that is, the functor `C ⟶ spaces.op` represented by `a`, has
`κ`-filtered classified total space, but it is not `κ`-right exact. -/
theorem not_isKappaRightExact_classifier_pointOvercategory {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : ¬ IsKappaFiltered C κ) (a : C _⦋0⦌) :
    let F := rightFibrationClassifier
      (simplicialOvercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C))
    IsKappaFiltered (pullback F universalRightFibration.{u}.hom) κ ∧ ¬ IsKappaRightExact F κ := by
  refine ⟨(isKappaFiltered_rightFibrationClassifier_iff _
    (isRightFibration_simplicialOvercategoryProjection _) κ).2
      (isKappaFiltered_simplicialOvercategory_point hκ a), fun hF ↦ hC ?_⟩
  exact (isKappaFiltered_iff_shared _ κ).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff C κ).1
      ((isKappaFiltered_iff_shared _ κ).1 hF.isKappaFiltered_source_of_spaces))

/-- The discrete category on two points is not `κ`-filtered. -/
theorem not_isKappaFiltered_nerve_twoPoints {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ¬ IsKappaFiltered (nerve (PUnit.{u + 1} ⊕ PUnit.{u + 1})) κ := by
  rw [isKappaFiltered_nerve_iff hκ]
  intro h
  obtain ⟨b, hb⟩ := h Set.univ (hasCardinalLT_of_finite _ κ hκ.aleph0_le)
  rcases b with b | b
  · exact Sum.not_inr_le_inl (hb (Sum.inr PUnit.unit) trivial)
  · exact Sum.not_inl_le_inr (hb (Sum.inl PUnit.unit) trivial)

/-- **HTT Remark 5.3.2.11, last assertion.** There is a right fibration `p : E ⟶ C` of small
quasicategories with `E` filtered whose classifying functor is not right exact. For every
regular cardinal `κ` the witness has `κ`-filtered `E` and its classifying functor is not
`κ`-right exact. Here `C` is the discrete category on two points, and `p` is the overcategory
projection of one of them, equivalently the inclusion of that point. -/
theorem exists_isKappaFiltered_not_isKappaRightExact_classifier :
    ∃ (E C : SSet.{u}) (_ : C.Quasicategory) (p : E ⟶ C), IsRightFibration p ∧
      ∀ κ : Cardinal.{v}, κ.IsRegular → IsKappaFiltered E κ ∧
        IsKappaFiltered (pullback (rightFibrationClassifier p) universalRightFibration.{u}.hom) κ ∧
          ¬ IsKappaRightExact (rightFibrationClassifier p) κ := by
  let C : SSet.{u} := nerve (PUnit.{u + 1} ⊕ PUnit.{u + 1})
  let a : C _⦋0⦌ := ComposableArrows.mk₀ (Sum.inl PUnit.unit)
  exact ⟨_, C, inferInstance, _, isRightFibration_simplicialOvercategoryProjection
    (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C), fun κ hκ ↦
      ⟨isKappaFiltered_simplicialOvercategory_point hκ a,
        not_isKappaRightExact_classifier_pointOvercategory hκ
          (not_isKappaFiltered_nerve_twoPoints hκ) a⟩⟩

end Classifier

end

end HigherToposTheory
