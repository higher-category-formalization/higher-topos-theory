module

public import HigherToposTheory.Chapter5.PresentableRightLimitSections
public import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter5.SpacesCotensorPoints
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter6.UniversalCartesianTransport
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors

/-!
# The legs of a limit cone in `Cat∞` as evaluation functors

[HTT Corollary 3.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 9, 2017, printed p. 216) identifies the limit of a diagram `p : K → Cat∞ᵒᵖ` with the
∞-category of Cartesian sections of a Cartesian fibration classified by `p`. The printed proofs
of HTT Theorem 5.5.3.18 and HTT Theorem 6.3.3.1 use the stronger fact that under this
identification the legs of the limit cone are the evaluation functors at the vertices of `K`.

This file proves that refinement, up to equivalence of functors (`AreEquivalentFunctors`: a
square with categorical equivalences on the two other sides which commutes up to homotopy).

* `areEquivalentFunctors_cartesianSectionsEvaluation_of_catInfinityEdgeOf`: let `χ : S → Cat∞ᵒᵖ`
  classify the Cartesian fibration `p` of its classifier pullback, and let `a` be an edge of `S`
  whose image under `χ` is the opposite of the edge given by a functor `F : C → D`. If evaluation
  of Cartesian sections of `p` at `a(1)` is a categorical equivalence, then evaluation at `a(0)`
  is equivalent to (the universe lift of) `F`.
* `areEquivalentFunctors_cartesianSectionsEvaluation_simplicialLeftConeLeg`: for any cone
  `q : K◁ → Cat∞`, evaluation at the vertex `k` of the Cartesian sections of the classifier
  pullback of the opposite cone is equivalent to the leg of `q` at `k`.
* `areEquivalentFunctors_restrictedCartesianSectionsEvaluation_simplicialLeftConeLeg`: if
  moreover `q` is a limit diagram, the same holds for the Cartesian sections of the restriction
  of that classifier pullback to `Kᵒᵖ`, the fibration classified by the diagram itself.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial CategoryTheory.Prod

universe w

namespace HigherToposTheory

noncomputable section

open CartesianSections

/-- Equivalent functors have equivalent universe lifts. -/
theorem AreEquivalentFunctors.uliftFunctor_map {A B A' B' : SSet.{w}} [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') :
    AreEquivalentFunctors ((SSet.uliftFunctor.{w + 1, w}).map f)
      ((SSet.uliftFunctor.{w + 1, w}).map f') := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨(SSet.uliftFunctor.{w + 1, w}).map a, (SSet.uliftFunctor.{w + 1, w}).map b,
    categoricalEquivalences_uliftFunctor_map ha, categoricalEquivalences_uliftFunctor_map hb, ?_⟩
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact hab.uliftFunctor_map

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Edge functors as evaluations of Cartesian sections.** Let `χ : S ⟶ Cat∞ᵒᵖ` classify the
Cartesian fibration `p` of `cartesianClassifierPullback χ`, and let `a` be an edge of `S` whose
image under `χ` is the opposite of the edge of `Cat∞` given by a functor `F : C ⟶ D`. If
evaluation of Cartesian sections of `p` at `a(1)` is a categorical equivalence, then evaluation
of Cartesian sections at `a(0)` is equivalent to the universe lift of `F`. -/
theorem areEquivalentFunctors_cartesianSectionsEvaluation_of_catInfinityEdgeOf
    {S : SSet.{w + 1}} (χ : S ⟶ catInfinity.{w}.op)
    (a : (Δ[1] : SSet.{w + 1}) ⟶ S) {C D : SmallQuasicategory.{w}} (F : C.1 ⟶ D.1)
    (ha : a ≫ χ = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (catInfinityEdgeOf F))
    (h₁ : SSet.categoricalEquivalences (cartesianSectionsEvaluation
      (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 1)))) :
    AreEquivalentFunctors (cartesianSectionsEvaluation
        (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 0)))
      ((SSet.uliftFunctor.{w + 1, w}).map F) := by
  let L := SSet.uliftFunctor.{w + 1, w}
  let Z := cartesianClassifierPullback χ
  let p := Z.hom.hom
  let χ' := χ ≫ catInfinity.oppositeIso.hom
  let qAmb := ambientUniversalProjection.{w}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection
  have hpb : IsPullback (MarkedSSet.forget.map
      (pullback.fst ambientMarkedUniversalProjection.hom (MarkedSSet.sharp.map χ'))) p qAmb χ' :=
    (IsPullback.of_hasPullback ambientMarkedUniversalProjection.hom
      (MarkedSSet.sharp.map χ')).map MarkedSSet.forget
  have hp : IsCartesianFibration p := isCartesianFibration_of_isPullback hpb hqAmb
  have hπ (e : (Δ[1] : SSet.{w + 1}) ⟶ _) (he : IsCartesianEdge p e) :
      IsCartesianEdge qAmb (e ≫ MarkedSSet.forget.map
        (pullback.fst ambientMarkedUniversalProjection.hom (MarkedSSet.sharp.map χ'))) :=
    (hqAmb.isCartesianEdge_iff_of_isPullback hpb e).1 he
  let b := a ≫ χ'
  have hqb : IsCartesianFibration (pullback.snd qAmb b) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb b) hqAmb
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (cartesianSections p : SSet.{w + 1}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hp
  let : (pullback qAmb (edgeEndpointPoint b 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (edgeEndpointPoint b 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  obtain ⟨gU, hgU⟩ := (IntervalCorrespondence.ofEdge qAmb b).exists_isAssociatedRight hqb
  have hT := areHomotopic_cartesianSectionsEvaluation_of_isAssociatedRight p hqAmb hpb.w hπ a gU hgU
  obtain ⟨u₁, u₀, hu₁, hu₀, hHom⟩ := ambientUniversalEdgePullback_areHomotopic b gU hgU
  let C' := ambientOppositeEdgeSource b
  let D' := ambientOppositeEdgeTarget b
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  let : (ambientMarkedValue (op C')).obj.Quasicategory := (quasicategory_ulift_iff C'.1).2 C'.2
  let : (ambientMarkedValue (op D')).obj.Quasicategory := (quasicategory_ulift_iff D'.1).2 D'.2
  let s₀ := a.app _ (stdSimplex.obj₀Equiv.symm 0)
  let s₁ := a.app _ (stdSimplex.obj₀Equiv.symm 1)
  have hφ₀ : SSet.categoricalEquivalences (fiberMap p hpb.w s₀) :=
    have := isIso_fiberMap p hpb s₀
    SSet.categoricalEquivalences.of_isIso _
  have hφ₁ : SSet.categoricalEquivalences (fiberMap p hpb.w s₁) :=
    have := isIso_fiberMap p hpb s₁
    SSet.categoricalEquivalences.of_isIso _
  -- Evaluation at `a(0)` against the universal pullback functor along `b`.
  have e₁ : AreEquivalentFunctors (cartesianSectionsEvaluation p s₀) gU :=
    ⟨cartesianSectionsEvaluation p s₁ ≫ fiberMap p hpb.w s₁, fiberMap p hpb.w s₀,
      SSet.categoricalEquivalences.comp_mem _ _ h₁ hφ₁, hφ₀, by
        rw [Category.assoc]; exact hT.symm⟩
  -- The universal pullback functor against the edge functor of `b`.
  have e₂ : AreEquivalentFunctors gU (L.map (ambientOppositeEdgeFunctor b)) :=
    AreEquivalentFunctors.symm ⟨u₁, u₀, hu₁, hu₀, hHom.symm⟩
  -- The edge functor of `b` against `F`.
  have hb : b = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (catInfinityEdgeOf F) ≫
      catInfinity.oppositeIso.{w}.hom := by
    dsimp only [b, χ']; rw [← Category.assoc, ha, Category.assoc]
  let : D.1.Quasicategory := D.2
  have e₃ := areEquivalentFunctors_ambientOppositeEdgeFunctor F
  rw [← hb] at e₃
  exact e₁.trans (e₂.trans e₃.uliftFunctor_map)

/-! ### The legs of a cone -/

private theorem app_edge_eq_yonedaEquiv {X : SSet.{w}} (a : (Δ[1] : SSet.{w}) ⟶ X) (i : Fin 2) :
    a.app _ (stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv (edgeEndpointPoint a i) :=
  (SSet.yonedaEquiv_const _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem δ_zero_comp_opIso_inv {X : SSet.{w}} (g : (Δ[1] : SSet.{w}) ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map g =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ g) := by
  have hNat := stdSimplex_opIso_inv_naturality.{w} (SimplexCategory.δ (0 : Fin 2))
  have hRev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 2) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
  rw [hRev] at hNat
  rw [← Category.assoc]
  change (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫ _ = _
  rw [hNat, Category.assoc, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem δ_one_comp_opIso_inv {X : SSet.{w}} (g : (Δ[1] : SSet.{w}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map g =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ g) := by
  have hNat := stdSimplex_opIso_inv_naturality.{w} (SimplexCategory.δ (1 : Fin 2))
  have hRev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 2) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
  rw [hRev] at hNat
  rw [← Category.assoc]
  change (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫ _ = _
  rw [hNat, Category.assoc, ← Functor.map_comp]
  rfl

private theorem opIso_inv_comp_const {X : SSet.{w}} (k : X _⦋0⦌) :
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const k : (Δ[0] : SSet.{w}) ⟶ X) =
      SSet.const (opObjEquiv.symm k) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv (K : SSet.{w}) :
    simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K) := by
  rw [Iso.comp_inv_eq]
  change simplicialJoinInr K.op Δ[0] = ((stdSimplex.opIso ⦋0⦌).inv ≫
    opFunctor.map (simplicialJoinInl Δ[0] K)) ≫ (simplicialJoinOpIso Δ[0] K).hom ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
  rw [Category.assoc, ← Category.assoc (opFunctor.map _)]
  change _ = _ ≫ (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
    (simplicialJoinOpIso Δ[0] K).hom) ≫ _
  rw [simplicialJoinOpIso_inl]
  have hn := simplicialJoinInr_naturality (𝟙 K.op) (stdSimplex.opIso.{w} ⦋0⦌).hom
  erw [hn, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **The legs of a cone in `Cat∞` as evaluation functors.** Let `q : K◁ → Cat∞` be a cone and
let `Z` be the classifier pullback of its opposite `(Kᵒᵖ)▷ → Cat∞ᵒᵖ`. If the leg of `q` at a
vertex `k` of `K` is the edge given by a functor `F`, then evaluation of Cartesian sections of `Z`
at the vertex `k` of `Kᵒᵖ` is equivalent to the universe lift of `F`. (Evaluation at the cone
point is a trivial Kan fibration, since the cone point of `(Kᵒᵖ)▷` is right anodyne.) -/
theorem areEquivalentFunctors_cartesianSectionsEvaluation_simplicialLeftConeLeg
    {K : SSet.{w + 1}} (q : simplicialLeftCone K ⟶ catInfinity.{w}) (k : K _⦋0⦌)
    {C D : SmallQuasicategory.{w}} (F : C.1 ⟶ D.1)
    (hF : simplicialLeftConeLeg k ≫ q = catInfinityEdgeOf F) :
    AreEquivalentFunctors
      (cartesianSectionsEvaluation (cartesianClassifierPullback (oppositeLimitConeDiagram q)).hom.hom
        ((simplicialRightConeDiagram.app K.op).app _ (opObjEquiv.symm k)))
      ((SSet.uliftFunctor.{w + 1, w}).map F) := by
  let ι := simplicialRightConeDiagram.app K.op
  let pbar := oppositeLimitConeDiagram q
  let Z := cartesianClassifierPullback pbar
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp pbar
  have hp : IsCartesianFibration Z.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ).1
  let a : (Δ[1] : SSet.{w + 1}) ⟶ simplicialRightCone K.op :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialLeftConeLeg k) ≫
      (simplicialLeftConeOpIso K).hom
  have ha : a ≫ pbar = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf F) := by
    dsimp only [a, pbar, oppositeLimitConeDiagram]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, hF]
  have ha1 : a.app _ (stdSimplex.obj₀Equiv.symm 1) = simplicialRightConeVertex K.op := by
    rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_one]
    have h : stdSimplex.δ (0 : Fin 2) ≫ a = simplicialRightConePoint.app K.op := by
      dsimp only [a]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 0),
        δ_zero_comp_opIso_inv, simplicialLeftConeLeg_source,
        ← simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [h]
    rfl
  have ha0 : a.app _ (stdSimplex.obj₀Equiv.symm 0) = ι.app _ (opObjEquiv.symm k) := by
    rw [app_edge_eq_yonedaEquiv, edgeEndpointPoint_zero]
    have h : stdSimplex.δ (1 : Fin 2) ≫ a = SSet.const (opObjEquiv.symm k) ≫ ι := by
      dsimp only [a]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 1),
        δ_one_comp_opIso_inv, simplicialLeftConeLeg_target, Functor.map_comp,
        ← opIso_inv_comp_const, Category.assoc, Category.assoc,
        ← simplicialLeftConeOpIso_inv_diagram, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc]
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hev : SSet.categoricalEquivalences
      (cartesianSectionsEvaluation Z.hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 1))) := by
    rw [ha1]
    have hb : SSet.const (simplicialRightConeVertex K.op) = simplicialRightConePoint.app K.op :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
    have hv : rightAnodyneExtensions
        (SSet.const (X := (Δ[0] : SSet.{w + 1})) (simplicialRightConeVertex K.op)) := by
      rw [hb]
      exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
        (isRightAnodyne_simplicialRightConePoint K.op)
    exact categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne _ hp _ hv)
  have h := areEquivalentFunctors_cartesianSectionsEvaluation_of_catInfinityEdgeOf pbar a F ha hev
  rwa [ha0] at h

set_option backward.isDefEq.respectTransparency false in
/-- **The legs of a limit cone in `Cat∞` as evaluation functors (HTT Corollary 3.3.3.2, as used
in the proofs of HTT Theorems 5.5.3.18 and 6.3.3.1).** Let `q : K◁ → Cat∞` be a limit cone, and
let `Y → Kᵒᵖ` be the restriction to `Kᵒᵖ` of the classifier pullback of the opposite cone, a
Cartesian fibration classified by the diagram of `q`. If the leg of `q` at a vertex `k` of `K` is
the edge given by a functor `F`, then evaluation of Cartesian sections of `Y` at `k` is equivalent
to the universe lift of `F`. The underlying equivalence of sources identifies the ∞-category of
Cartesian sections of `Y` with the cone point of `q`. -/
theorem areEquivalentFunctors_restrictedCartesianSectionsEvaluation_simplicialLeftConeLeg
    {K : SSet.{w + 1}} (q : simplicialLeftCone K ⟶ catInfinity.{w}) (hq : IsLimitDiagram q)
    (k : K _⦋0⦌) {C D : SmallQuasicategory.{w}} (F : C.1 ⟶ D.1)
    (hF : simplicialLeftConeLeg k ≫ q = catInfinityEdgeOf F) :
    AreEquivalentFunctors
      (cartesianSectionsEvaluation
        (pullback.snd (cartesianClassifierPullback (oppositeLimitConeDiagram q)).hom.hom
          (simplicialRightConeDiagram.app K.op)) (opObjEquiv.symm k))
      ((SSet.uliftFunctor.{w + 1, w}).map F) := by
  let ι := simplicialRightConeDiagram.app K.op
  let pbar := oppositeLimitConeDiagram q
  let Z := cartesianClassifierPullback pbar
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp pbar
  have hp : IsCartesianFibration Z.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ).1
  have hlim : IsLimitDiagram (oppositeCoconeDiagram pbar) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  let N := naturalOver Z.hom.hom hp
  have hN := rlp_naturalOver Z.hom.hom hp
  have hcl : CartesianFibrationClassifiedBy N pbar :=
    cartesianFibrationClassifiedBy_of_iso (naturalOverIso Z hZ hp)
  have hres : SSet.categoricalEquivalences (cartesianSectionsRestriction Z.hom.hom hp ι) :=
    categoricalEquivalences_cartesianSectionsRestriction_of_markedSectionRestriction N hN hp ι
      ((isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar N hN hcl).1 hlim)
  have hY : IsCartesianFibration (pullback.snd Z.hom.hom ι) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom ι) hp
  let s := opObjEquiv.symm k
  let : (cartesianSections Z.hom.hom : SSet.{w + 1}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hp
  let : (cartesianSections (pullback.snd Z.hom.hom ι) : SSet.{w + 1}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hY
  let : (pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{w + 1})) (ι.app _ s))).Quasicategory :=
    PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hp _
  let : (pullback (pullback.snd Z.hom.hom ι)
      (SSet.const (X := (Δ[0] : SSet.{w + 1})) s)).Quasicategory :=
    PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hY _
  have hc := cartesianSectionsRestriction_comp_evaluation Z.hom.hom hp ι s
  have e₁ : AreEquivalentFunctors (cartesianSectionsEvaluation Z.hom.hom (ι.app _ s))
      (cartesianSectionsEvaluation (pullback.snd Z.hom.hom ι) s) :=
    ⟨cartesianSectionsRestriction Z.hom.hom hp ι, (strictFiberPullbackIso Z.hom.hom ι s).inv, hres,
      SSet.categoricalEquivalences.of_isIso _, by
        rw [← hc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        exact .refl _⟩
  exact e₁.symm.trans (areEquivalentFunctors_cartesianSectionsEvaluation_simplicialLeftConeLeg q k F hF)

end

end HigherToposTheory
