module

public import HigherToposTheory.Chapter5.CompactYonedaInInd

import HigherToposTheory.Chapter2.UndercategoryFiberFullFaithfulness
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter6.SlicePresentability
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Adjoint `κ`-continuity and preservation of `κ`-compact objects (HTT Proposition 5.5.7.2)

Formalizes [HTT Proposition 5.5.7.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=519)
(April 9, 2017, printed p. 501; Hub `#4034`):

Given a regular cardinal `κ` and an adjoint pair `F ⊣ G` between quasicategories equipped with
small `κ`-filtered colimits:
- Direction (1): whenever the right adjoint `G` preserves small `κ`-filtered colimits, the left
  adjoint `F` maps every `κ`-compact vertex in `C` to a `κ`-compact vertex in `D`
  (`isKappaCompactObject_map_of_isSmallKappaContinuous`, delegating to
  `IsQuasicategoryLeftAdjoint.isKappaCompactObject_image`).
- Direction (2): conversely, assuming `C` is `κ`-accessible (`IsKappaAccessible C κ`, defined via
  a categorical equivalence `Ind_κ(C₀) ⟶ C` for a small quasicategory `C₀`), if `F` sends every
  `κ`-compact vertex in `C` to a `κ`-compact vertex in `D`, then `G` preserves all small
  `κ`-filtered colimits (`isSmallKappaContinuous_of_preservesKappaCompactObjects`).
- Equivalence (`isSmallKappaContinuous_iff_preservesKappaCompactObjects`): under accessibility of
  `C` and existence of small `κ`-filtered colimits in `D`, continuity of `G` at rank `κ` is
  equivalent to `F` sending `κ`-compact vertices to `κ`-compact vertices.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.CartesianIntervalCorrespondence
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.AdjointKappaContinuity

noncomputable section

/-! ### Section 1: Accessibility and invariance under categorical equivalence -/

/-- Literal HTT Definition 5.4.2.1: a quasicategory `C : SSet.{u + 1}` is `κ`-accessible if there
exists a small quasicategory `C₀ : SSet.{u}` and a categorical equivalence `Ind_κ(C₀) ⟶ C`. -/
@[expose]
def IsKappaAccessible (C : SSet.{u + 1}) (κ : Cardinal.{v}) : Prop :=
  ∃ (C₀ : SSet.{u}) (_ : C₀.Quasicategory)
    (e : (indObjects C₀ κ : SSet.{u + 1}) ⟶ C), categoricalEquivalences e

/-- `κ`-accessibility is preserved along categorical equivalences. -/
theorem IsKappaAccessible.of_categoricalEquivalences {C D : SSet.{u + 1}}
    {κ : Cardinal.{v}} (hC : IsKappaAccessible.{u, v} C κ)
    {f : C ⟶ D} (hf : categoricalEquivalences f) :
    IsKappaAccessible.{u, v} D κ := by
  obtain ⟨C₀, _, e, he⟩ := hC
  exact ⟨C₀, inferInstance, e ≫ f, categoricalEquivalences.comp_mem _ _ he hf⟩

/-- `κ`-accessibility is invariant under categorical equivalences between quasicategories. -/
theorem isKappaAccessible_iff_of_categoricalEquivalences {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {f : C ⟶ D} (hf : categoricalEquivalences f) :
    IsKappaAccessible.{u, v} C κ ↔ IsKappaAccessible.{u, v} D κ := by
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  exact ⟨fun hC ↦ hC.of_categoricalEquivalences hf, fun hD ↦ hD.of_categoricalEquivalences hg⟩

private theorem hasSmallKappaFilteredColimits_of_categoricalEquivalences
    {C D : SSet.{u}} [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    HasSmallKappaFilteredColimits.{u, v, w} D κ := by
  let : C.Quasicategory := hC.quasicategory
  exact ⟨inferInstance, hC.isRegular, fun hK p ↦
    exists_colimitDiagram_of_categoricalEquivalences he (fun d ↦ hC.exists_colimit hK d) p⟩

/-- Every `κ`-accessible quasicategory admits `u`-small `κ`-filtered colimits. -/
theorem IsKappaAccessible.hasSmallKappaFilteredColimits {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : IsKappaAccessible.{u, v} C κ) :
    HasSmallKappaFilteredColimits.{u + 1, v, u} C κ := by
  obtain ⟨C₀, _, e, he⟩ := hC
  exact hasSmallKappaFilteredColimits_of_categoricalEquivalences he
    (hasSmallKappaFilteredColimits_indObjects C₀ hκ)

/-- Every categorical equivalence carries `κ`-compact objects to `κ`-compact objects. -/
theorem IsKappaCompactObject.of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} {e : C ⟶ D} (he : categoricalEquivalences e)
    {x : C _⦋0⦌} (hx : IsKappaCompactObject.{u, v, w} κ x) :
    IsKappaCompactObject.{u, v, w} κ (e.app (op ⦋0⦌) x) := by
  have hD : HasSmallKappaFilteredColimits.{u, v, w} D κ :=
    hasSmallKappaFilteredColimits_of_categoricalEquivalences he hx.1
  obtain ⟨eInv, hInvE, hEInv⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hAdj : IsQuasicategoryLeftAdjoint e eInv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hInvE)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hEInv)
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, hEInv, hInvE⟩
  have hG : IsSmallKappaContinuous.{u, v, w} eInv κ :=
    ⟨hD, inferInstance, fun _ c hc ↦
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences eInv).2 heInv) c).2 hc⟩
  exact hAdj.isKappaCompactObject_image hG hx

/-! ### Section 2: Symmetric adjunction comparison for `compactTestCone` -/

private abbrev point {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x

private abbrev sliceRestriction {K X S : SSet.{u}} (p : K ⟶ X) (b : S ⟶ X) : Over S :=
  Over.mk (pullback.snd (simplicialUndercategoryProjection p) b)

private theorem leftFibrations_sliceRestriction {K X S : SSet.{u}} [X.Quasicategory]
    (p : K ⟶ X) (b : S ⟶ X) : leftFibrations (sliceRestriction p b).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))

private def sliceRestrictionMap {K L X Y S : SSet.{u}} (p : K ⟶ X) (b : S ⟶ X)
    (q : X ⟶ Y) (i : L ⟶ K) {r : L ⟶ Y} (hr : i ≫ p ≫ q = r)
    {b' : S ⟶ Y} (hb : b ≫ q = b') :
    sliceRestriction p b ⟶ sliceRestriction r b' :=
  Over.homMk (pullback.lift
    (pullback.fst _ _ ≫ simplicialUndercategoryChange p i q hr)
    (pullback.snd _ _) (by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
        pullback.condition, Category.assoc, hb])) (pullback.lift_snd ..)

private def sliceRestrictionFiberIso {K X S : SSet.{u}} (p : K ⟶ X) (b : S ⟶ X)
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback v).obj (sliceRestriction p b)).left ≅
      simplicialUndercategoryFiber p (v ≫ b) := by
  let π := simplicialUndercategoryProjection p
  let h₁ := IsPullback.of_hasPullback (pullback.snd π b) v
  let h₂ := IsPullback.of_hasPullback π b
  exact (h₁.paste_horiz h₂).isoPullback

private theorem sliceRestrictionFiberIso_naturality {K L X Y S : SSet.{u}}
    (p : K ⟶ X) (b : S ⟶ X) (q : X ⟶ Y) (i : L ⟶ K) {r : L ⟶ Y} (hr : i ≫ p ≫ q = r)
    {b' : S ⟶ Y} (hb : b ≫ q = b') (v : (Δ[0] : SSet.{u}) ⟶ S) :
    ((Over.pullback v).map (sliceRestrictionMap p b q i hr hb)).left ≫
      (sliceRestrictionFiberIso r b' v).hom =
      (sliceRestrictionFiberIso p b v).hom ≫
        simplicialUndercategoryFiberChange p i q hr (v ≫ b) (by rw [Category.assoc, hb]) := by
  apply pullback.hom_ext
  · simp [sliceRestrictionFiberIso, sliceRestrictionMap, simplicialUndercategoryFiberChange_fst]
  · simp [sliceRestrictionFiberIso, sliceRestrictionMap, simplicialUndercategoryFiberChange_snd]

private theorem sliceRestriction_zigzag {K L X Y S : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : K ⟶ X) (b : S ⟶ X) (q : X ⟶ Y) (i : L ⟶ K) {r : L ⟶ Y} (hr : i ≫ p ≫ q = r)
    {b' : S ⟶ Y} (hb : b ≫ q = b')
    (hf : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      simplicialGeometricWeakEquivalences
        (simplicialUndercategoryFiberChange p i q hr (v ≫ b) (by rw [Category.assoc, hb]))) :
    LeftFibrationCovariantZigzag (sliceRestriction p b) (sliceRestriction r b') := by
  apply LeftFibrationCovariantZigzag.of_vertexFibres (sliceRestrictionMap p b q i hr hb)
    (leftFibrations_sliceRestriction p b) (leftFibrations_sliceRestriction r b')
  intro v
  let W := simplicialGeometricWeakEquivalences.{u}
  change W _
  exact (W.cancel_right_of_respectsIso _ (sliceRestrictionFiberIso r b' v).hom).mp (by
    rw [sliceRestrictionFiberIso_naturality, W.cancel_left_of_respectsIso]
    exact hf v)

private theorem pointSliceRestriction_zigzag {X Y S : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (x : X _⦋0⦌) (b : S ⟶ X) (q : X ⟶ Y) {b' : S ⟶ Y} (hb : b ≫ q = b')
    (hf : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      HasSimplicialHomotopyInverse (leftMappingSpaceMap q x (SSet.yonedaEquiv (v ≫ b)))) :
    LeftFibrationCovariantZigzag (sliceRestriction (point x) b)
      (sliceRestriction (point (q.app (op ⦋0⦌) x)) b') := by
  apply sliceRestriction_zigzag (q := q) (i := 𝟙 _) (hr := by rw [Category.id_comp, SSet.const_comp])
    (hb := hb)
  intro y
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  rw [hasSimplicialHomotopyInverse_simplicialUndercategoryPointFiberChange_iff,
    leftMappingSpacePostcomp_eq_leftMappingSpaceMap, SSet.yonedaEquiv_const]
  exact hf y

private theorem pullbackZigzag {X S : SSet.{u}} {A B : Over X}
    (h : LeftFibrationCovariantZigzag A B) (b : S ⟶ X) :
    LeftFibrationCovariantZigzag ((Over.pullback b).obj A) ((Over.pullback b).obj B) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel P Q h =>
    obtain ⟨hp, hq, f, hf⟩ := h
    apply LeftFibrationCovariantZigzag.of_vertexFibres ((Over.pullback b).map f)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq)
    intro v
    let e := Over.pullbackComp v b
    have hn :
        ((Over.pullback (v ≫ b)).map f).left ≫ (e.hom.app Q).left =
          (e.hom.app P).left ≫ ((Over.pullback v).map ((Over.pullback b).map f)).left :=
      congrArg Over.Hom.left (e.hom.naturality f)
    let L := Over.forget (Δ[0] : SSet.{u})
    let : IsIso (e.hom.app P).left := (L.mapIso (e.app P)).isIso_hom
    let : IsIso (e.hom.app Q).left := (L.mapIso (e.app Q)).isIso_hom
    let W := simplicialGeometricWeakEquivalences.{u}
    change W _
    apply (W.cancel_left_of_respectsIso (e.hom.app P).left _).mp
    rw [← hn, W.cancel_right_of_respectsIso]
    exact (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf (v ≫ b)

private abbrev edgeInitial : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
private abbrev edgeFinal : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)

private theorem baseJoin_ext {A B : SSet.{u}} {f g : simplicialJoin A B ⟶ (Δ[1] : SSet.{u})}
    (ha : simplicialJoinInl A B ≫ f = simplicialJoinInl A B ≫ g)
    (hb : simplicialJoinInr A B ≫ f = simplicialJoinInr A B ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  intro a
  rcases simplicialJoin_vertex_mem_range A B a with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha _) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb _) x

private def baseJoinCone (B : SSet.{u}) :
    {f : simplicialJoin (Δ[1] : SSet.{u}) B ⟶ Δ[1] //
      simplicialJoinInl Δ[1] B ≫ f = 𝟙 _ ∧
      simplicialJoinInr Δ[1] B ≫ f = stdSimplex.isTerminalObj₀.from B ≫ edgeFinal} := by
  let t := stdSimplex.isTerminalObj₀.from B
  let k := simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ t)
  let σ := stdSimplex.σ (1 : Fin 2)
  refine ⟨k ≫ (simplicialJoinStdIso 1 0).hom ≫ σ, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      simplicialJoinStdIso_inl]
    change stdSimplex.map _ ≫ stdSimplex.map _ = 𝟙 _
    rw [← Functor.map_comp]
    exact (congrArg stdSimplex.map (show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
      SimplexCategory.σ 1 = 𝟙 _ by
        ext i
        fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_id _ _)
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
    rw [← Functor.map_comp]
    congr 1
    ext i
    fin_cases i
    rfl

private theorem rlp_cocartesianFiberInitial {X : SSet.{u}} (p : X ⟶ Δ[1])
    (e : (Δ[1] : SSet.{u}) ⟶ X) (hp : e ≫ p = 𝟙 _) (he : IsCocartesianEdge p e)
    (z : (Δ[0] : SSet.{u}) ⟶ X) (hz : z ≫ p = edgeFinal) :
    (monomorphisms SSet.{u}).rlp
      (simplicialUndercategoryFiberChange (r := edgeInitial ≫ e) e edgeInitial (𝟙 X)
        (by rw [Category.comp_id]) z (Category.comp_id z)) := by
  let i := edgeInitial.{u}
  let E := simplicialUndercategory e
  let A := simplicialUndercategory (i ≫ e)
  let V := relativeSimplicialUndercategory i e p
  let R : E ⟶ V := simplicialUndercategoryRelativeComparison i e p
  let a : E ⟶ A := simplicialUndercategoryChange e i (𝟙 X) (by simp)
  let b := simplicialUndercategoryChange (i ≫ e) (𝟙 (Δ[0] : SSet.{u})) p (r := i ≫ e ≫ p) (by simp)
  let d := simplicialUndercategoryChange (e ≫ p) i (𝟙 (Δ[1] : SSet.{u}))
    (r := i ≫ e ≫ p) (by simp)
  have hR₁ : R ≫ pullback.fst b d = a :=
    simplicialUndercategoryRelativeComparison_fst i e p
  have hR₂ : R ≫ pullback.snd b d =
      simplicialUndercategoryChange e (𝟙 _) p (r := e ≫ p) (by simp) :=
    simplicialUndercategoryRelativeComparison_snd i e p
  have hR : (monomorphisms SSet.{u}).rlp R := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms,
      trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared]
    exact (isCocartesianEdge_iff_shared p e).1 he
  intro J K m hm
  constructor
  intro u v sq
  let U := simplicialUndercategoryFiber e z
  let W := simplicialUndercategoryFiber (i ≫ e) z
  let ρ : U ⟶ W := simplicialUndercategoryFiberChange e i (𝟙 X) (by simp) z (by simp)
  let j := pullback.fst (simplicialUndercategoryProjection e) z
  let k := pullback.fst (simplicialUndercategoryProjection (i ≫ e)) z
  have hρ : ρ ≫ k = j ≫ a := simplicialUndercategoryFiberChange_fst ..
  have huv : u ≫ j ≫ a = m ≫ v ≫ k := by
    rw [← hρ, ← Category.assoc, sq.w, Category.assoc]
  let w : K ⟶ simplicialUndercategory (e ≫ p) :=
    (simplicialUndercategoryHomEquiv (e ≫ p) K).symm
      ⟨(baseJoinCone K).val, (baseJoinCone K).property.1.trans hp.symm⟩
  have hw : w ≫ simplicialUndercategoryProjection (e ≫ p) =
      stdSimplex.isTerminalObj₀.from K ≫ edgeFinal := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact (baseJoinCone K).property.2
  have hterminal {T : SSet.{u}} (l : T ⟶ (Δ[0] : SSet.{u})) :
      l = stdSimplex.isTerminalObj₀.from T := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hwcomp : (v ≫ k) ≫ b = w ≫ d := by
    apply (simplicialUndercategoryHomEquiv (i ≫ e ≫ p) K).injective
    apply Subtype.ext
    apply baseJoin_ext
    · exact ((simplicialUndercategoryHomEquiv _ _ _).property).trans
        ((simplicialUndercategoryHomEquiv _ _ _).property).symm
    · have hb₀ : b ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (i ≫ e) ≫ p :=
        simplicialUndercategoryChange_projection _ _ _ _
      have hd₀ : d ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (e ≫ p) := by
        rw [show d ≫ simplicialUndercategoryProjection (i ≫ e ≫ p) =
          simplicialUndercategoryProjection (e ≫ p) ≫ 𝟙 _ from simplicialUndercategoryChange_projection _ _ _ _,
          Category.comp_id]
      rw [← simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryProjection_homEquiv,
        Category.assoc (v ≫ k), Category.assoc w, hb₀, hd₀, hw]
      change (v ≫ k) ≫ simplicialUndercategoryProjection (i ≫ e) ≫ p = _
      rw [Category.assoc, ← Category.assoc k, pullback.condition]
      simp only [Category.assoc, hz]
      exact congrArg (· ≫ edgeFinal) (hterminal (v ≫ pullback.snd _ _))
  let bot : K ⟶ V := pullback.lift (v ≫ k) w hwcomp
  have hs : (u ≫ j) ≫ R = m ≫ bot := by
    apply pullback.hom_ext
    · change (u ≫ j) ≫ R ≫ pullback.fst b d = m ≫ bot ≫ pullback.fst b d
      rw [hR₁, show bot ≫ pullback.fst b d = v ≫ k from pullback.lift_fst .., Category.assoc]
      exact huv
    · change (u ≫ j) ≫ R ≫ pullback.snd b d = m ≫ bot ≫ pullback.snd b d
      rw [hR₂, show bot ≫ pullback.snd b d = w from pullback.lift_snd ..]
      apply (simplicialUndercategoryHomEquiv (e ≫ p) J).injective
      apply Subtype.ext
      apply baseJoin_ext
      · exact ((simplicialUndercategoryHomEquiv _ _ _).property).trans
          ((simplicialUndercategoryHomEquiv _ _ _).property).symm
      · rw [← simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryProjection_homEquiv]
        have hpost : simplicialUndercategoryChange e (𝟙 _) p
              (r := e ≫ p) (by simp) ≫ simplicialUndercategoryProjection (e ≫ p) =
            simplicialUndercategoryProjection e ≫ p :=
          simplicialUndercategoryChange_projection _ _ _ _
        simp only [Category.assoc] at ⊢
        rw [hpost, ← Category.assoc j, pullback.condition, hw]
        simp only [Category.assoc, hz]
        have ht : u ≫ pullback.snd (simplicialUndercategoryProjection e) z =
            m ≫ stdSimplex.isTerminalObj₀.from K := stdSimplex.isTerminalObj₀.hom_ext _ _
        exact congrArg (· ≫ edgeFinal) ht
  obtain ⟨lift⟩ := (hR m hm).sq_hasLift (CommSq.mk hs) |>.exists_lift
  have hl : lift.l ≫ a = v ≫ k := by
    simpa only [R, bot, Category.assoc, pullback.lift_fst,
      simplicialUndercategoryRelativeComparison_fst] using
      congrArg (· ≫ pullback.fst _ _) lift.fac_right
  have hlp : lift.l ≫ simplicialUndercategoryProjection e = v ≫ pullback.snd _ _ ≫ z := by
    have h := congrArg (· ≫ simplicialUndercategoryProjection (i ≫ e)) hl
    rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
      Category.assoc, pullback.condition] at h
    exact h
  let k' : K ⟶ U := pullback.lift lift.l (v ≫ pullback.snd _ _) (by rw [hlp, Category.assoc])
  refine CommSq.HasLift.mk' ⟨k', ?_, ?_⟩
  · apply pullback.hom_ext
    · simpa only [k', Category.assoc, pullback.lift_fst] using lift.fac_left
    · simp only [k', Category.assoc, pullback.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · simp only [Category.assoc, simplicialUndercategoryFiberChange_fst, k', pullback.lift_fst_assoc]
      exact hl
    · simp only [Category.assoc, simplicialUndercategoryFiberChange_snd, k', pullback.lift_snd]

private theorem leftMappingSpaceInvertible_of_cylinderMap
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (q : X ⟶ Y) (x y : X _⦋0⦌) [IsIso (cylinderMappingFiberMap q x y)] :
    HasSimplicialHomotopyInverse (leftMappingSpaceMap q x y) := by
  let Q := toKanHomotopyCategory.{u}
  let x' := q.app (op ⦋0⦌) x
  let y' := q.app (op ⦋0⦌) y
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (leftMappingSpace x' y').KanComplex := leftMappingSpace_kanComplex x' y'
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  have h := congrArg Q.map (leftMappingSpaceToCylinderFiber_naturality q x y)
  simp only [Functor.map_comp] at h
  have hs : IsIso (Q.map (leftMappingSpaceToCylinderFiber x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)
  have ht : IsIso (Q.map (leftMappingSpaceToCylinderFiber x' y')) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x' y')
  have hi : IsIso (Q.map (leftMappingSpaceMap q x y) ≫ Q.map (leftMappingSpaceToCylinderFiber x' y')) :=
    h ▸ inferInstance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right (Q.map (leftMappingSpaceMap q x y))
      (Q.map (leftMappingSpaceToCylinderFiber x' y')))

private theorem isIso_rightMappingSpaceMap_targetInclusion
    {C D : SSet.{u}} [D.Quasicategory] (g : D ⟶ C) (x y : D _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (correspondence g).targetInclusion x y) := by
  let N := correspondence g
  let f : N.total ⟶ Δ[1] := N.projection
  let t : (Δ[0] : SSet.{u}) ⟶ Δ[1] := point (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  let j := N.target
  let p := pullback.fst f t
  change IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (j ≫ p) x y)
  rw [rightMappingSpaceMap_comp]
  have hp : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap p
      (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)) := by
    let a := j.app (op ⦋0⦌) x
    let b := j.app (op ⦋0⦌) y
    have pb := isPullback_rightMappingSpaceMap (IsPullback.of_hasPullback f t) a b
    have h0 (z : pullback f t _⦋0⦌) :
        (pullback.snd f t).app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have h1 (z : pullback f t _⦋0⦌) :
        f.app (op ⦋0⦌) (p.app (op ⦋0⦌) z) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := f) (g := t)) (op ⦋0⦌)) z
    have hT0 : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
        ((pullback.snd f t).app (op ⦋0⦌) a) ((pullback.snd f t).app (op ⦋0⦌) b)) := by
      rw [h0 a, h0 b]
      exact isTerminal_rightMappingSpace_stdSimplex (le_refl (0 : Fin 1))
    have hT1 : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
        (f.app (op ⦋0⦌) (p.app (op ⦋0⦌) a)) (f.app (op ⦋0⦌) (p.app (op ⦋0⦌) b))) := by
      rw [h1 a, h1 b]
      exact isTerminal_rightMappingSpace_stdSimplex (le_refl (1 : Fin 2))
    have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMapTo t
        ((pullback.snd f t).app (op ⦋0⦌) a) ((pullback.snd f t).app (op ⦋0⦌) b)
        (congrArg (fun k : pullback f t ⟶ Δ[1] ↦ k.app (op ⦋0⦌) a)
          (IsPullback.of_hasPullback f t).w.symm)
        (congrArg (fun k : pullback f t ⟶ Δ[1] ↦ k.app (op ⦋0⦌) b)
          (IsPullback.of_hasPullback f t).w.symm)) :=
      ⟨⟨hT0.from _, hT0.hom_ext _ _, hT1.hom_ext _ _⟩⟩
    rw [← pb.isoPullback_hom_fst]
    infer_instance
  have hj : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y) := by
    let e := asIso j
    have hSq : IsPullback j (𝟙 D) e.inv (𝟙 D) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]; exact e.hom_inv_id⟩
    have pbj := isPullback_rightMappingSpaceMap hSq x y
    let x₀ := (𝟙 D : D ⟶ D).app (op ⦋0⦌) x
    let y₀ := (𝟙 D : D ⟶ D).app (op ⦋0⦌) y
    have hId {x' y' : D _⦋0⦌}
        (hx : (𝟙 D : D ⟶ D).app (op ⦋0⦌) x₀ = x')
        (hy : (𝟙 D : D ⟶ D).app (op ⦋0⦌) y₀ = y') :
        IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMapTo (𝟙 D) x₀ y₀ hx hy) := by
      subst hx hy
      have hEq : LeanFormalizations.Quasicategories.rightMappingSpaceMapTo (𝟙 D) x₀ y₀
          (x' := x₀) (y' := y₀) rfl rfl = 𝟙 _ := by
        apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
          (LeanFormalizations.Quasicategories.rightMappingSpace x₀ y₀) x₀ y₀).injective
        apply Subtype.ext
        simpa only [Category.id_comp, Category.comp_id] using
          rightMappingSpaceMapTo_homEquiv (𝟙 D) x₀ y₀ (x' := x₀) (y' := y₀) rfl rfl (𝟙 _)
      rw [hEq]
      infer_instance
    have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMapTo (𝟙 D)
        ((𝟙 D : D ⟶ D).app (op ⦋0⦌) x) ((𝟙 D : D ⟶ D).app (op ⦋0⦌) y)
        (congrArg (fun k : D ⟶ D ↦ k.app (op ⦋0⦌) x) hSq.w.symm)
        (congrArg (fun k : D ⟶ D ↦ k.app (op ⦋0⦌) y) hSq.w.symm)) := hId _ _
    rw [← pbj.isoPullback_hom_fst]
    infer_instance
  infer_instance

private theorem isRightAnodyne_edgeFinal : IsRightAnodyne (edgeFinal.{u}) := by
  let e : (Δ[0] : SSet.{u}) ≅ (Λ[1, (1 : Fin 2)] : SSet.{u}) :=
    { hom := SSet.horn.ι (1 : Fin 2) (0 : Fin 2) (by decide)
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := (cancel_mono (Λ[1, (1 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι).1 (by
        ext d x
        obtain ⟨j, hj1, hjNot⟩ := (SSet.mem_horn_iff_notMem_range x.val (1 : Fin 2)).1 x.property
        have hj0 : j = 0 := by fin_cases j <;> simp_all
        subst hj0
        apply stdSimplex.ext
        intro v
        have hNe : stdSimplex.asOrderHom x.val v ≠ 0 := fun h0 ↦ hjNot ⟨v, h0⟩
        have hRhs : stdSimplex.asOrderHom x.val v = 1 := by
          generalize hw : stdSimplex.asOrderHom x.val v = w at hNe ⊢
          fin_cases w
          · exact absurd rfl hNe
          · rfl
        have hLhs : stdSimplex.asOrderHom
            (((stdSimplex.isTerminalObj₀.from Λ[1, (1 : Fin 2)].toSSet ≫
              SSet.horn.ι (1 : Fin 2) (0 : Fin 2) (by decide) ≫
              (Λ[1, (1 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι).app d) x) v = 1 := by
          simp only [SSet.horn.ι_ι]
          exact congrArg (Fin.succAbove (0 : Fin 2)) (Fin.eq_zero _)
        exact hLhs.trans hRhs.symm) }
  have hFac : edgeFinal.{u} = e.hom ≫ (Λ[1, (1 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι := by
    simp [e, edgeFinal]
  rw [isRightAnodyne_iff_rightAnodyneExtensions, hFac]
  let : IsIso e.hom := e.isIso_hom
  apply rightFibrations.llp.comp_mem _ _ (llp_of_isIso _ _)
  exact fun _ _ q hq ↦ hq _ (rightHornInclusions.intro (1 : Fin 2) (by decide))

private theorem adjunctionSliceComparison {C D S : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G)
    (x : C _⦋0⦌) (b : S ⟶ D) :
    LeftFibrationCovariantZigzag (sliceRestriction (point (F.app (op ⦋0⦌) x)) b)
      (sliceRestriction (point x) (b ≫ G)) := by
  let N := correspondence G
  let I := N.targetInclusion
  let J := N.sourceInclusion
  let β := b ≫ I
  let Q := toKanHomotopyCategory.{u}
  let : InnerFibration N.projection := (isCartesianFibration_correspondence G).innerFibration
  let : N.total.Quasicategory := quasicategory_of_innerFibration N.projection
  obtain ⟨H, hH⟩ := isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint h
  let e : (Δ[1] : SSet.{u}) ⟶ N.total := IntervalCorrespondence.intervalEdge x ≫ H.hom
  have hp : e ≫ N.projection = 𝟙 _ := by
    rw [Category.assoc]
    exact H.edge_over x
  have he : IsCocartesianEdge N.projection e := hH x
  have h₀ : edgeInitial ≫ e = point (J.app (op ⦋0⦌) x) := by
    change stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x ≫ H.hom = _
    rw [← Category.assoc]
    have hEdge0 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x =
        SSet.const x ≫ IntervalCorrespondence.intervalFace C 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace]
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const]
        exact stdSimplex.δ_one_eq_const
    rw [hEdge0, Category.assoc, H.atSource, SSet.const_comp]
  have h₁ : edgeFinal ≫ e = point (I.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)) := by
    change stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x ≫ H.hom = _
    rw [← Category.assoc]
    have hEdge1 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x =
        SSet.const x ≫ IntervalCorrespondence.intervalFace C 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace]
      · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const]
        exact stdSimplex.δ_zero_eq_const
    rw [hEdge1, Category.assoc, H.atTarget, SSet.const_comp]
    rfl
  have htarget : ∀ z : (Δ[0] : SSet.{u}) ⟶ S, (z ≫ β) ≫ N.projection = edgeFinal := by
    intro z
    have hi : I ≫ N.projection = stdSimplex.isTerminalObj₀.from D ≫ edgeFinal := by
      change (N.target ≫ pullback.fst _ _) ≫ N.projection = _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change _ ≫ point (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = _
      have ht : point (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = edgeFinal :=
        stdSimplex.δ_zero_eq_const.symm
      exact congrArg₂ (· ≫ ·) (stdSimplex.isTerminalObj₀.hom_ext _ _) ht
    rw [Category.assoc, show β = b ≫ I from rfl, Category.assoc, hi,
      ← Category.assoc b, ← Category.assoc, show z ≫ b ≫ stdSimplex.isTerminalObj₀.from D = 𝟙 _
        from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  have hD : LeftFibrationCovariantZigzag (sliceRestriction (point (F.app (op ⦋0⦌) x)) b)
      (sliceRestriction (edgeFinal ≫ e) β) := by
    rw [h₁]
    apply pointSliceRestriction_zigzag _ b I rfl
    intro y
    apply (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap I _ _).2
    let a := F.app (op ⦋0⦌) x
    let v := SSet.yonedaEquiv (y ≫ b)
    let : (LeanFormalizations.Quasicategories.rightMappingSpace a v).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a v
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (I.app (op ⦋0⦌) a) (I.app (op ⦋0⦌) v)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (I.app (op ⦋0⦌) a) (I.app (op ⦋0⦌) v)
    let := isIso_rightMappingSpaceMap_targetInclusion G a v
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (Q.map_isIso _)
  have hLast : LeftFibrationCovariantZigzag (sliceRestriction e β)
      (sliceRestriction (edgeFinal ≫ e) β) := by
    apply sliceRestriction_zigzag e β (𝟙 N.total) edgeFinal (by rw [Category.comp_id]) (Category.comp_id _)
    intro v
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (by
        rw [SSet.rlp_monomorphisms]
        exact trivialKanFibrations_simplicialUndercategoryFiberRestrict e edgeFinal
          isRightAnodyne_edgeFinal (v ≫ β)))
  have hFirst : LeftFibrationCovariantZigzag (sliceRestriction e β)
      (sliceRestriction (edgeInitial ≫ e) β) := by
    apply sliceRestriction_zigzag e β (𝟙 N.total) edgeInitial (by rw [Category.comp_id]) (Category.comp_id _)
    intro v
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_cocartesianFiberInitial
        N.projection e hp he (v ≫ β) (htarget v)))
  have hx : (sourceCoordinate G).app (op ⦋0⦌) (J.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sourceInclusion_sourceCoordinate G) _) x
  have hC : LeftFibrationCovariantZigzag (sliceRestriction (edgeInitial ≫ e) β)
      (sliceRestriction (point x) (b ≫ G)) := by
    have hpC : β ≫ sourceCoordinate G = b ≫ G := by
      rw [show β = b ≫ N.targetInclusion from rfl, Category.assoc, targetInclusion_sourceCoordinate]
    have hc := pointSliceRestriction_zigzag (J.app (op ⦋0⦌) x) β (sourceCoordinate G) hpC (fun v ↦ by
      rw [show β = b ≫ I from rfl, ← Category.assoc, SSet.yonedaEquiv_comp]
      have hi := isIso_cylinderMappingFiberMap_sourceCoordinate G x (SSet.yonedaEquiv (v ≫ b))
      exact leftMappingSpaceInvertible_of_cylinderMap _ _ _)
    rw [hx] at hc
    rwa [h₀]
  exact Relation.EqvGen.trans _ _ _ hD (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ hLast) (Relation.EqvGen.trans _ _ _ hFirst hC))

/-- Symmetric adjunction equivalence on corepresented test cones: for any adjunction `F ⊣ G`,
vertex `x` of `C`, and cone `c` in `D`, the corepresented functor of `F x` sends `c` to a colimit
cone in spaces if and only if the corepresented functor of `x` sends `c ≫ G` to a colimit cone. -/
theorem isColimitDiagram_compactTestCone_comp_iff_of_leftAdjoint
    {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G)
    (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ D) :
    IsColimitDiagram (compactTestCone (F.app (op ⦋0⦌) x) c) ↔
      IsColimitDiagram (compactTestCone x (c ≫ G)) := by
  rw [isColimitDiagram_compactTestCone_iff, isColimitDiagram_compactTestCone_iff]
  exact LeftFibrationCovariantZigzag.geometric_restriction_iff
    (adjunctionSliceComparison h x c) (simplicialRightConeDiagram.app K)

/-! ### Section 3: HTT Proposition 5.5.7.2 -/

private theorem isColimitDiagram_of_fullSubcategory_ι {K C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}))
    (hq : IsColimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsColimitDiagram q := by
  let i := (fullSubcategory C P).ι
  let p := simplicialRightConeDiagram.app K ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d := (simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialUndercategoryVertexEquiv p c).val = q := by
    rw [Equiv.apply_symm_apply]
  have hd : (simplicialUndercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val, hc]
    rfl
  rw [← hc]
  apply (isInfinityColimit_iff_isColimitDiagram p c).1
  apply isInfinityColimit_of_fullSubcategory P p c
  change IsInfinityColimit (p ≫ i) d
  rw [isInfinityColimit_iff_isColimitDiagram (p ≫ i) d, hd]
  exact hq

/-- **HTT Proposition 5.5.7.2(1)**: for an adjoint pair `F ⊣ G` between quasicategories, if the
right adjoint `G` preserves small `κ`-filtered colimits then the left adjoint `F` maps `κ`-compact
vertices to `κ`-compact vertices. -/
theorem isKappaCompactObject_map_of_isSmallKappaContinuous
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G)
    {κ : Cardinal.{v}} (hG : IsSmallKappaContinuous.{u, v, w} G κ)
    {x : C _⦋0⦌} (hx : IsKappaCompactObject.{u, v, w} κ x) :
    IsKappaCompactObject.{u, v, w} κ (F.app (op ⦋0⦌) x) :=
  h.isKappaCompactObject_image hG hx

/-- Core case of **HTT Proposition 5.5.7.2(2)** for `C = Ind_κ(C₀)`: if `F : Ind_κ(C₀) ⇄ D : G`
is an adjunction into a quasicategory admitting `u`-small `κ`-filtered colimits and `F` sends every
Yoneda vertex `j(x)` to a `κ`-compact object of `D`, then `G` is `κ`-continuous. -/
theorem isSmallKappaContinuous_of_indObjects_preservesCompact
    (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F : (indObjects C₀ κ : SSet.{u + 1}) ⟶ D} {G : D ⟶ (indObjects C₀ κ : SSet.{u + 1})}
    (h : IsQuasicategoryLeftAdjoint F G)
    (hF : ∀ x : C₀ _⦋0⦌,
      IsKappaCompactObject.{u + 1, v, u} κ (F.app (op ⦋0⦌) (printedIndYonedaVertex hκ x))) :
    IsSmallKappaContinuous.{u + 1, v, u} G κ := by
  let : D.Quasicategory := hD.quasicategory
  refine ⟨hD, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
  have hEval : ∀ x : C₀ _⦋0⦌, IsColimitDiagram ((c ≫ G) ≫ printedIndEvaluation κ x) := by
    intro x
    have hFx : IsColimitDiagram (compactTestCone (F.app (op ⦋0⦌) (printedIndYonedaVertex hκ x)) c) :=
      (hF x).2 hK c hc
    have hComp : IsColimitDiagram (compactTestCone (printedIndYonedaVertex hκ x) (c ≫ G)) :=
      (isColimitDiagram_compactTestCone_comp_iff_of_leftAdjoint h
        (printedIndYonedaVertex hκ x) c).1 hFx
    have hGeom := (isColimitDiagram_compactTestCone_iff (printedIndYonedaVertex hκ x) (c ≫ G)).1 hComp
    let p := simplicialUndercategoryProjection
      (SSet.const (printedIndYonedaVertex hκ x) : Δ[0] ⟶ (indObjects C₀ κ : SSet.{u + 1}))
    let q := printedIndEvaluation κ x
    let V := Over.mk pointedSpacesProjection.{u}
    have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection _)
    have hp' : leftFibrations (pullback.snd p (c ≫ G)) := leftFibrations.pullback_snd _ _ hp
    have hq : leftFibrations ((Over.pullback ((c ≫ G) ≫ q)).obj V).hom :=
      leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
    have hs := pullbackZigzag (printedIndEvaluation_corepresentable hκ x) (c ≫ G)
    have hs' : LeftFibrationCovariantZigzag
        (Over.mk (pullback.snd p (c ≫ G)))
        (Over.mk (pullback.snd pointedSpacesProjection ((c ≫ G) ≫ q))) :=
      Relation.EqvGen.trans _ _ _ hs
        (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp (c ≫ G) q).app V).symm hq)
    exact ((classifiedLeftFibrationColimitConditions_tfae ((c ≫ G) ≫ q) _ hp' hs').out 1 3).2 hGeom
  have hPres : IsColimitDiagram ((c ≫ G) ≫ (indObjects C₀ κ).ι) := by
    let cg : simplicialRightCone K ⟶ functorSimplicialSet (SSet.uliftFunctor.obj C₀.op) spaces.{u} :=
      (c ≫ G) ≫ (indObjects C₀ κ).ι
    change IsColimitDiagram cg
    apply (isColimitDiagram_functorSimplicialSet_iff cg (fun s ↦ ?_)).2
    · intro s
      let x : C₀ _⦋0⦌ := SSet.opObjEquiv s.down
      have hs : s = printedYonedaEvaluationVertex x := by
        apply ULift.ext
        exact (Equiv.symm_apply_apply SSet.opObjEquiv s.down).symm
      rw [hs]
      have hEq : cg ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
          (c ≫ G) ≫ printedIndEvaluation κ x := Category.assoc _ _ _
      exact Eq.mpr (congrArg IsColimitDiagram hEq) (hEval x)
    · let x : C₀ _⦋0⦌ := SSet.opObjEquiv s.down
      have hs : s = printedYonedaEvaluationVertex x := by
        apply ULift.ext
        exact (Equiv.symm_apply_apply SSet.opObjEquiv s.down).symm
      rw [hs]
      refine ⟨(c ≫ G) ≫ printedIndEvaluation κ x, ?_, hEval x⟩
      have hEq : cg ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
          (c ≫ G) ≫ printedIndEvaluation κ x := Category.assoc _ _ _
      exact congrArg (simplicialRightConeDiagram.app K ≫ ·) hEq
  exact isColimitDiagram_of_fullSubcategory_ι _ (c ≫ G) hPres

/-- **HTT Proposition 5.5.7.2(2)**: for an adjoint pair `F ⊣ G` with `C` accessible at rank `κ`
and `D` equipped with small `κ`-filtered colimits, if `F` sends every `κ`-compact vertex of `C`
to a `κ`-compact vertex of `D`, then `G` preserves small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_of_preservesKappaCompactObjects
    {C D : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : IsKappaAccessible.{u, v} C κ)
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G)
    (hF : ∀ x : C _⦋0⦌,
      IsKappaCompactObject.{u + 1, v, u} κ x →
        IsKappaCompactObject.{u + 1, v, u} κ (F.app (op ⦋0⦌) x)) :
    IsSmallKappaContinuous.{u + 1, v, u} G κ := by
  let : D.Quasicategory := hD.quasicategory
  obtain ⟨C₀, _, e, he⟩ := hC
  obtain ⟨eInv, hInvE, hEInv⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, hEInv, hInvE⟩
  have hEInvH : AreHomotopic (eInv ≫ e) (𝟙 C) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hEInv
  have hAdj' : IsQuasicategoryLeftAdjoint (e ≫ F) (G ≫ eInv) :=
    h.of_categoricalEquivalences he (categoricalEquivalences.id_mem D)
      (by rw [Category.comp_id]; exact AreHomotopic.refl _)
      (by
        rw [Category.assoc, Category.id_comp]
        simpa only [Category.comp_id] using hEInvH.comp_left G)
  have hF' : ∀ x : C₀ _⦋0⦌,
      IsKappaCompactObject.{u + 1, v, u} κ ((e ≫ F).app (op ⦋0⦌) (printedIndYonedaVertex hκ x)) := by
    intro x
    exact hF (e.app (op ⦋0⦌) (printedIndYonedaVertex hκ x))
      (IsKappaCompactObject.of_categoricalEquivalences he
        (isKappaCompactObject_printedIndYonedaVertex hκ x))
  have hG' : IsSmallKappaContinuous.{u + 1, v, u} (G ≫ eInv) κ :=
    isSmallKappaContinuous_of_indObjects_preservesCompact C₀ hκ hD hAdj' hF'
  refine ⟨hD, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
  have hColim : IsColimitDiagram ((c ≫ G) ≫ eInv) :=
    Eq.mpr (congrArg IsColimitDiagram (Category.assoc c G eInv))
      (hG'.preserves_colimit hK c hc)
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences eInv).2 heInv)
    (c ≫ G)).1 hColim

/-- **HTT Proposition 5.5.7.2 (combined equivalence)**: given a regular cardinal `κ` and an adjoint
pair `F ⊣ G` with `C` accessible at rank `κ` and `D` equipped with small `κ`-filtered colimits,
`G` preserves small `κ`-filtered colimits iff `F` maps `κ`-compact vertices of `C` to `κ`-compact
vertices of `D`. -/
theorem isSmallKappaContinuous_iff_preservesKappaCompactObjects
    {C D : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : IsKappaAccessible.{u, v} C κ)
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G) :
    IsSmallKappaContinuous.{u + 1, v, u} G κ ↔
      ∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, v, u} κ x →
          IsKappaCompactObject.{u + 1, v, u} κ (F.app (op ⦋0⦌) x) := by
  let : D.Quasicategory := hD.quasicategory
  exact ⟨fun hG _ hx ↦ isKappaCompactObject_map_of_isSmallKappaContinuous h hG hx,
    fun hF ↦ isSmallKappaContinuous_of_preservesKappaCompactObjects hκ hC hD h hF⟩

end

end HigherToposTheory.AdjointKappaContinuity
