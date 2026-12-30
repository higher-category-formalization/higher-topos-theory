module

public import HigherToposTheory.Chapter5.KappaCofinalCommonImage
public import HigherToposTheory.Chapter5.ColimitsHomotopyPullbacks
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.FilteredRestriction
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Filtered Joyal homotopy pullbacks

[HTT Lemma 5.4.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=464),
April 2017, printed pp. 446–447. Left-fibration projections lift and detect
the bounded filtered colimits in the undercategories and in the corrected
restriction construction. A fibrant replacement is used to realize a pair
of equivalent images, and the comparison recovers a vertex of the original
homotopy Cartesian square.

In the last application of 5.4.6.3 the two functors are `κ`-cofinal.
The simplicial sets and the ordinal indexing `κ` share a universe as in
the common-image lemma. The cardinal `τ` can lie in another universe.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (exists_edge_of_homotopyCategory_hom exists_coherentIso_of_isomorphic_vertices
    simplicialJoinStdIso_zero_zero_inl simplicialJoinStdIso_zero_zero_inr)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem boundedColimits_of_leftFibration {C D : SSet.{u}}
    {r : C ⟶ D} (hr : IsLeftFibration r) {κ : Cardinal.{v}} {τ : Cardinal.{w}}
    (hD : HasKappaFilteredColimitsBelow D κ τ) : HasKappaFilteredColimitsBelow C κ τ := by
  intro T hsmall hT d
  obtain ⟨c, hc, hcol⟩ := hD hsmall hT (d ≫ r)
  obtain ⟨c', hc', _, hcol'⟩ :=
    exists_colimitDiagram_lift_of_isLeftFibration r hr hT.isWeaklyContractible d c hc hcol
  exact ⟨c', hc', hcol'⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesBoundedColimits_of_leftFibration_square {A B C D : SSet.{u}}
    {a : A ⟶ C} {b : B ⟶ D} {f : A ⟶ B} {g : C ⟶ D}
    (sq : CommSq f a b g) (ha : IsLeftFibration a) (hb : IsLeftFibration b)
    {κ : Cardinal.{v}} {τ : Cardinal.{w}} (hg : PreservesKappaFilteredColimitsBelow g κ τ) :
    PreservesKappaFilteredColimitsBelow f κ τ := by
  intro T hsmall hT c hc
  have h := hT.isWeaklyContractible
  apply (isColimitDiagram_iff_comp_of_isLeftFibration b hb h _).2
  rw [Category.assoc, sq.w, ← Category.assoc]
  exact hg hsmall hT _ ((isColimitDiagram_iff_comp_of_isLeftFibration a ha h _).1 hc)

private theorem boundedColimits_of_joyalSquare {P X B Y : SSet.{u}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q) {κ : Cardinal.{v}} {τ : Cardinal.{w}}
    (hX : HasKappaFilteredColimitsBelow X κ τ) (hB : HasKappaFilteredColimitsBelow B κ τ)
    (hp : PreservesKappaFilteredColimitsBelow p κ τ) (hq : PreservesKappaFilteredColimitsBelow q κ τ) :
    HasKappaFilteredColimitsBelow P κ τ ∧ PreservesKappaFilteredColimitsBelow a κ τ := by
  refine ⟨?_, ?_⟩
  · intro K hsmall hK d
    exact (sq.colimitDiagrams (hX hsmall hK) (hB hsmall hK) (hp hsmall hK) (hq hsmall hK) d).2
  · intro K hsmall hK c hc
    exact ((sq.colimitDiagrams (hX hsmall hK) (hB hsmall hK) (hp hsmall hK) (hq hsmall hK) _).1
      c rfl |>.1 hc).1

private theorem lift_vertex_iso_of_categoricalFibration {X Y : SSet.{u}}
    {p : X ⟶ Y} [X.Quasicategory] [Y.Quasicategory] (hp : categoricalFibrations p)
    {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (e : HomotopyCategory.mk (p.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y) :
    ∃ x' : X _⦋0⦌, p.app (op ⦋0⦌) x' = y ∧
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk x') := by
  obtain ⟨interval, h₀, h₁⟩ := exists_coherentIso_of_isomorphic_vertices e
  let s : CommSq (SSet.const x) coherentIso.sourceInclusion p interval := ⟨by
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, h₀]⟩
  let : HasLiftingProperty coherentIso.sourceInclusion p :=
    hp _ ⟨stdSimplex.isTerminalObj₀.mono_from _, coherentIso.categoricalEquivalence_sourceInclusion⟩
  have hx₀ : s.lift.app (op ⦋0⦌) coherentIso.x₀ = x := by
    have h := congrArg SSet.yonedaEquiv s.fac_left
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    simpa only [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const] using h
  have hx₁ : p.app (op ⦋0⦌) (s.lift.app (op ⦋0⦌) coherentIso.x₁) = y :=
    (congrArg (fun f : coherentIso ⟶ Y ↦ f.app (op ⦋0⦌) coherentIso.x₁) s.fac_right).trans h₁
  let edge := (coherentIso.hom.map s.lift).ofEq hx₀ rfl
  have : IsIso (HomotopyCategory.homMk edge) :=
    (isIso_homMk_iff_nonempty_invStruct edge).2 ⟨(coherentIso.invStructHom.map s.lift).ofEq rfl⟩
  exact ⟨_, hx₁, ⟨asIso (HomotopyCategory.homMk edge)⟩⟩

/-- Equivalent original images give a vertex whose two original projections
are equivalent to the two supplied vertices. -/
private theorem exists_vertex_of_equivalent_images {P X B Y : SSet.{u}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q) {x : X _⦋0⦌} {y : B _⦋0⦌}
    (e : HomotopyCategory.mk (p.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (q.app (op ⦋0⦌) y)) :
    ∃ v : P _⦋0⦌, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk (a.app (op ⦋0⦌) v)) ∧
      Nonempty (HomotopyCategory.mk y ≅ HomotopyCategory.mk (b.app (op ⦋0⦌) v)) := by
  obtain ⟨X', B', hB', p', q', i, j, hi, hj, hp, ei, ej, egap⟩ := sq.exists_replacement
  let : B'.Quasicategory := hB'
  let : InnerFibration p' := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hp)).1
  let : X'.Quasicategory := quasicategory_of_innerFibration p'
  let gap := joyalPullbackGap sq.toCommSq i j hi hj
  have ex : p'.app (op ⦋0⦌) (i.app (op ⦋0⦌) x) = p.app (op ⦋0⦌) x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hi _) x
  have ey : q'.app (op ⦋0⦌) (j.app (op ⦋0⦌) y) = q.app (op ⦋0⦌) y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hj _) y
  obtain ⟨x', hx', ⟨eX⟩⟩ := lift_vertex_iso_of_categoricalFibration hp
    (eqToIso (congrArg HomotopyCategory.mk ex) ≪≫ e ≪≫ eqToIso (congrArg HomotopyCategory.mk ey.symm))
  let pb := IsPullback.of_hasPullback p' q'
  let : (pullback p' q').Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback pb (categoricalFibrations_le_quasicategoryIsofibrations _ hp)).1
  obtain ⟨t, htX, htB⟩ := Types.exists_of_isPullback (pb.app (op ⦋0⦌)) x' (j.app _ y) hx'
  let : (mapHomotopyCategory gap).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences egap
  obtain ⟨c, ⟨eP⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory gap) (HomotopyCategory.mk t)
  obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  have evX := (mapHomotopyCategory (pullback.fst p' q')).mapIso eP
  have evB := (mapHomotopyCategory (pullback.snd p' q')).mapIso eP
  have hX : (pullback.fst p' q').app (op ⦋0⦌) (gap.app (op ⦋0⦌) v) =
      i.app (op ⦋0⦌) (a.app (op ⦋0⦌) v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (joyalPullbackGap_fst sq.toCommSq i j hi hj) _) v
  have hB : (pullback.snd p' q').app (op ⦋0⦌) (gap.app (op ⦋0⦌) v) =
      j.app (op ⦋0⦌) (b.app (op ⦋0⦌) v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (joyalPullbackGap_snd sq.toCommSq i j hi hj) _) v
  let : (mapHomotopyCategory i).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences ei
  let : (mapHomotopyCategory j).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences ej
  exact ⟨v, ⟨(mapHomotopyCategory i).preimageIso
    (eX ≪≫ eqToIso (congrArg HomotopyCategory.mk htX.symm) ≪≫ evX.symm ≪≫
      eqToIso (congrArg HomotopyCategory.mk hX))⟩,
    ⟨(mapHomotopyCategory j).preimageIso
      (eqToIso (congrArg HomotopyCategory.mk htB.symm) ≪≫ evB.symm ≪≫
        eqToIso (congrArg HomotopyCategory.mk hB))⟩⟩

private theorem flip_joyalSquare {P X B Y : SSet.{u}} [X.Quasicategory]
    [B.Quasicategory] [Y.Quasicategory] {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q) : IsJoyalHomotopyCartesian b a q p := by
  let : ModelCategory SSet.{u} := joyalModelCategory
  let R := FibrantCospanResolution.ofCospan p q
  let S : FibrantCospanResolution q p :=
    { base := R.base
      left := R.right
      right := R.left
      f := R.g
      g := R.f
      k := R.k
      i := R.j
      j := R.i
      i_f := R.j_g
      j_g := R.i_f
      fibrant_base := R.fibrant_base
      fibration_f := R.fibration_g
      fibration_g := R.fibration_f
      weakEquivalence_k := R.weakEquivalence_k
      weakEquivalence_i := R.weakEquivalence_j
      weakEquivalence_j := R.weakEquivalence_i }
  have h := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq.toCommSq).1 sq
  let : WeakEquivalence (R.comparison sq.toCommSq) := (isHomotopyPullback_iff _ R).1 h
  have hcomp : S.comparison sq.toCommSq.flip =
      R.comparison sq.toCommSq ≫ (pullbackSymmetry R.f R.g).hom := by
    apply pullback.hom_ext
    · rw [FibrantCospanResolution.comparison_fst, Category.assoc,
        pullbackSymmetry_hom_comp_fst, FibrantCospanResolution.comparison_snd]
    · rw [FibrantCospanResolution.comparison_snd, Category.assoc,
        pullbackSymmetry_hom_comp_snd, FibrantCospanResolution.comparison_fst]
  apply (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq.toCommSq.flip).2
  apply (isHomotopyPullback_iff _ S).2
  rw [hcomp]
  infer_instance

private theorem smallOfLiftLE {K : SSet.{u}} {κ : Cardinal.{u}} {τ : Cardinal.{v}}
    (hκτ : Cardinal.lift.{v} κ ≤ Cardinal.lift.{u} τ)
    (hK : HasCardinalLT K.N κ) : HasCardinalLT K.N τ :=
  (hasCardinalLT_lift_iff K.N τ).1 (((hasCardinalLT_lift_iff K.N κ).2 hK).of_le hκτ)

private theorem filteredOfLiftLE {X : SSet.{u}} {κ : Cardinal.{u}} {τ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hκτ : Cardinal.lift.{v} κ ≤ Cardinal.lift.{u} τ)
    (hX : IsKappaFiltered X τ) : IsKappaFiltered X κ :=
  (isKappaFiltered_lift_iff X κ).1
    (((isKappaFiltered_lift_iff X τ).2 hX).of_le (Cardinal.isRegular_lift_iff.2 hκ) hκτ)

set_option backward.isDefEq.respectTransparency false in
private theorem pointUndercategoryEdge {X : SSet.{u}} (x : X _⦋0⦌)
    (z : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌) :
    Nonempty (X.Edge x ((simplicialUndercategoryProjection (SSet.const x)).app (op ⦋0⦌) z)) := by
  let d₀ : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let v := SSet.yonedaEquiv.symm z
  let c := simplicialUndercategoryHomEquiv d₀ Δ[0] v
  let e := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ c.val
  refine ⟨Edge.mk (SSet.yonedaEquiv e) ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← simplicialJoinStdIso_zero_zero_inl,
      Category.assoc]
    change SSet.yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ c.val) = _
    rw [Iso.hom_inv_id_assoc, c.property, SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← simplicialJoinStdIso_zero_zero_inr,
      Category.assoc]
    change SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ c.val) = _
    rw [Iso.hom_inv_id_assoc, ← simplicialUndercategoryProjection_homEquiv d₀ v,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private structure FilteredCofinalCospan {X B Y : SSet.{u}} (p : X ⟶ Y) (q : B ⟶ Y)
    (κ : Cardinal.{u}) (τ : Cardinal.{v}) : Prop where
  leftFiltered : IsKappaFiltered X τ
  rightFiltered : IsKappaFiltered B τ
  baseFiltered : IsKappaFiltered Y τ
  leftColimits : HasKappaFilteredColimitsBelow X κ τ
  rightColimits : HasKappaFilteredColimitsBelow B κ τ
  baseColimits : HasKappaFilteredColimitsBelow Y κ τ
  leftPreserves : PreservesKappaFilteredColimitsBelow p κ τ
  rightPreserves : PreservesKappaFilteredColimitsBelow q κ τ
  leftCofinal : IsKappaCofinal p κ
  rightCofinal : IsKappaCofinal q κ

private theorem FilteredCofinalCospan.flip {X B Y : SSet.{u}} {p : X ⟶ Y} {q : B ⟶ Y}
    {κ : Cardinal.{u}} {τ : Cardinal.{v}} (h : FilteredCofinalCospan p q κ τ) :
    FilteredCofinalCospan q p κ τ :=
  ⟨h.rightFiltered, h.leftFiltered, h.baseFiltered, h.rightColimits, h.leftColimits,
    h.baseColimits, h.rightPreserves, h.leftPreserves, h.rightCofinal, h.leftCofinal⟩

private theorem exists_vertex_of_filteredCofinalCospan {P X B Y : SSet.{u}} [P.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y} (sq : IsJoyalHomotopyCartesian a b p q)
    {κ : Cardinal.{u}} {τ : Cardinal.{v}} (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hκτ : Cardinal.lift.{v} κ < Cardinal.lift.{u} τ) (h : FilteredCofinalCospan p q κ τ) :
    Nonempty (P _⦋0⦌) := by
  let : X.Quasicategory := h.leftFiltered.1
  let : B.Quasicategory := h.rightFiltered.1
  let : Y.Quasicategory := h.baseFiltered.1
  obtain ⟨x, y, ⟨e⟩⟩ := exists_equivalent_images_of_isKappaCofinal hκ hτ hκτ
    (filteredOfLiftLE hκ hκτ.le h.leftFiltered) (filteredOfLiftLE hκ hκτ.le h.rightFiltered)
    (filteredOfLiftLE hκ hκτ.le h.baseFiltered) h.leftColimits h.rightColimits h.baseColimits
    h.leftPreserves h.rightPreserves h.leftCofinal h.rightCofinal
  obtain ⟨z, _, _⟩ := exists_vertex_of_equivalent_images sq e
  exact ⟨z⟩

set_option backward.isDefEq.respectTransparency false in
private theorem weaklyCofinal_left_of_filteredCofinalCospan {P X B Y : SSet.{u}} [P.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y} (sq : IsJoyalHomotopyCartesian a b p q)
    {κ : Cardinal.{u}} {τ : Cardinal.{v}} (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hκτ : Cardinal.lift.{v} κ < Cardinal.lift.{u} τ) (h : FilteredCofinalCospan p q κ τ) :
    IsWeaklyCofinal a := by
  let : X.Quasicategory := h.leftFiltered.1
  let : B.Quasicategory := h.rightFiltered.1
  let : Y.Quasicategory := h.baseFiltered.1
  intro x
  let d : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let r := d ≫ p
  let πX := simplicialUndercategoryProjection d
  let πY := simplicialUndercategoryProjection r
  let u := simplicialUndercategoryPostcomp d p
  let l := pullback.fst q πY
  let v := pullback.snd q πY
  have hw : CommSq u πX πY p := ⟨simplicialUndercategoryPostcompTo_projection d p rfl⟩
  have hz : CommSq v l πY q := ⟨pullback.condition.symm⟩
  have hπX := isLeftFibration_simplicialUndercategoryProjection d
  have hπY := isLeftFibration_simplicialUndercategoryProjection r
  have hsmall : HasCardinalLT (Δ[0] : SSet.{u}).N τ :=
    hasCardinalLT_of_finite _ τ hτ.aleph0_le
  have hA := h.leftFiltered.simplicialUndercategory hsmall d
  have hD := h.baseFiltered.simplicialUndercategory hsmall r
  have hM := isKappaFiltered_filteredRestriction hκ h.rightFiltered h.baseFiltered h.rightCofinal r hsmall
  let : (pullback q πY).Quasicategory := hM.1
  let : (simplicialUndercategory r).Quasicategory := hD.1
  have hRestriction : IsJoyalHomotopyCartesian v l πY q :=
    IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback q πY).flip
      (categoricalFibrations_of_isLeftFibration hπY)
  have hYcolim := boundedColimits_of_leftFibration hπY h.baseColimits
  have hπPres : PreservesKappaFilteredColimitsBelow πY κ τ := by
    intro T _ hT c hc
    exact (isColimitDiagram_iff_comp_of_isLeftFibration πY hπY hT.isWeaklyContractible c).1 hc
  obtain ⟨hMcolim, hvPres⟩ :=
    boundedColimits_of_joyalSquare hRestriction hYcolim h.rightColimits hπPres h.rightPreserves
  obtain ⟨s, t, ⟨e⟩⟩ := exists_equivalent_images_of_isKappaCofinal hκ hτ hκτ
    (filteredOfLiftLE hκ hκτ.le hA) (filteredOfLiftLE hκ hκτ.le hM)
    (filteredOfLiftLE hκ hκτ.le hD) (boundedColimits_of_leftFibration hπX h.leftColimits)
    hMcolim hYcolim
    (preservesBoundedColimits_of_leftFibration_square hw hπX hπY h.leftPreserves) hvPres
    (h.leftCofinal.simplicialUndercategoryPostcomp d)
    (isKappaCofinal_filteredRestriction h.rightCofinal r)
  have ep := (mapHomotopyCategory πY).mapIso e
  change HomotopyCategory.mk ((u ≫ πY).app (op ⦋0⦌) s) ≅
    HomotopyCategory.mk ((v ≫ πY).app (op ⦋0⦌) t) at ep
  rw [hw.w, hz.w] at ep
  obtain ⟨z, ⟨ex⟩, _⟩ := exists_vertex_of_equivalent_images sq ep
  obtain ⟨e₁⟩ := pointUndercategoryEdge x s
  obtain ⟨e₂, _⟩ := exists_edge_of_homotopyCategory_hom ex.hom
  exact ⟨z, ⟨e₁.comp e₂⟩⟩

private theorem FilteredCofinalCospan.undercategory {K P X B Y : SSet.{u}}
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : CommSq a b p q) (d : K ⟶ P) {κ : Cardinal.{u}} {τ : Cardinal.{v}}
    (h : FilteredCofinalCospan p q κ τ) (hK : HasCardinalLT K.N τ) :
    FilteredCofinalCospan
      (simplicialUndercategoryPostcompTo (d ≫ a) p (by rw [Category.assoc, sq.w, ← Category.assoc]))
      (simplicialUndercategoryPostcomp (d ≫ b) q) κ τ := by
  let : X.Quasicategory := h.leftFiltered.1
  let : B.Quasicategory := h.rightFiltered.1
  let : Y.Quasicategory := h.baseFiltered.1
  let dX := d ≫ a
  let dB := d ≫ b
  let dY := dB ≫ q
  have hp : dX ≫ p = dY := by
    dsimp only [dX, dY, dB]
    rw [Category.assoc, sq.w, ← Category.assoc]
  have hπX := isLeftFibration_simplicialUndercategoryProjection dX
  have hπB := isLeftFibration_simplicialUndercategoryProjection dB
  have hπY := isLeftFibration_simplicialUndercategoryProjection dY
  refine ⟨h.leftFiltered.simplicialUndercategory hK dX, h.rightFiltered.simplicialUndercategory hK dB,
    h.baseFiltered.simplicialUndercategory hK dY, boundedColimits_of_leftFibration hπX h.leftColimits,
    boundedColimits_of_leftFibration hπB h.rightColimits, boundedColimits_of_leftFibration hπY h.baseColimits,
    preservesBoundedColimits_of_leftFibration_square ⟨simplicialUndercategoryPostcompTo_projection dX p hp⟩
      hπX hπY h.leftPreserves,
    preservesBoundedColimits_of_leftFibration_square ⟨simplicialUndercategoryPostcompTo_projection dB q rfl⟩
      hπB hπY h.rightPreserves,
    ?_, h.rightCofinal.simplicialUndercategoryPostcomp dB⟩
  have aux {r : K ⟶ Y} (hr : dX ≫ p = r) :
      IsKappaCofinal (simplicialUndercategoryPostcompTo dX p hr) κ := by
    subst r
    exact h.leftCofinal.simplicialUndercategoryPostcomp dX
  exact aux hp

/-- **HTT Lemma 5.4.6.5.** The upper-left category in the original Joyal
homotopy Cartesian square is `τ`-filtered, and both original projections
are `κ`-cofinal. -/
theorem IsJoyalHomotopyCartesian.filtered_and_kappaCofinal {P X B Y : SSet.{u}} [P.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y} (sq : IsJoyalHomotopyCartesian a b p q)
    {κ : Cardinal.{u}} {τ : Cardinal.{v}} (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hκτ : Cardinal.lift.{v} κ < Cardinal.lift.{u} τ)
    (hX : IsKappaFiltered X τ) (hB : IsKappaFiltered B τ) (hY : IsKappaFiltered Y τ)
    (hXColim : HasKappaFilteredColimitsBelow X κ τ)
    (hBColim : HasKappaFilteredColimitsBelow B κ τ)
    (hYColim : HasKappaFilteredColimitsBelow Y κ τ)
    (hpColim : PreservesKappaFilteredColimitsBelow p κ τ)
    (hqColim : PreservesKappaFilteredColimitsBelow q κ τ)
    (hp : IsKappaCofinal p κ) (hq : IsKappaCofinal q κ) :
    IsKappaFiltered P τ ∧ IsKappaCofinal a κ ∧ IsKappaCofinal b κ := by
  let : X.Quasicategory := hX.1
  let : B.Quasicategory := hB.1
  let : Y.Quasicategory := hY.1
  let h : FilteredCofinalCospan p q κ τ :=
    ⟨hX, hB, hY, hXColim, hBColim, hYColim, hpColim, hqColim, hp, hq⟩
  refine ⟨(isKappaFiltered_iff_nonempty_simplicialUndercategory P hτ).2 ?_, ?_, ?_⟩
  · intro K hK d
    let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
    exact exists_vertex_of_filteredCofinalCospan (isJoyalHomotopyCartesian_simplicialUndercategory sq d)
      hκ hτ hκτ (h.undercategory sq.toCommSq d hK)
  · intro K hK _ d
    let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
    exact weaklyCofinal_left_of_filteredCofinalCospan (isJoyalHomotopyCartesian_simplicialUndercategory sq d)
      hκ hτ hκτ (h.undercategory sq.toCommSq d (smallOfLiftLE hκτ.le hK))
  · intro K hK _ d
    let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
    let s := flip_joyalSquare sq
    exact weaklyCofinal_left_of_filteredCofinalCospan (isJoyalHomotopyCartesian_simplicialUndercategory s d)
      hκ hτ hκτ (h.flip.undercategory s.toCommSq d (smallOfLiftLE hκτ.le hK))

end

end HigherToposTheory
