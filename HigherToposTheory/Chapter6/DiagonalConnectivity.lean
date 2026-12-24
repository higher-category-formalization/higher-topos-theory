module

public import HigherToposTheory.Chapter6.IteratedConstantCones
public import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals

/-!
# Connectivity and diagonals

Let `s : x → y` be a morphism with diagonal `δ : x → x ×_y x`. HTT Proposition 6.5.1.18 says that
`s` is `(m + 1)`-connective if and only if `s` is an effective epimorphism and `δ` is
`m`-connective. We prove it for finite `m` in every quasicategory with the exactness properties
`ConnectivityAmbient`, which hold in an ∞-topos (`IsInfinityTopos.connectivityAmbient`).

The diagonal is the constant map `v → v ^ (two points)` of the object `v` of the slice over `y`
given by `s`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Effective epimorphisms through monomorphisms -/

/-- A triangle over `x` in the homotopy category gives an edge of the slice over `x`. -/
theorem exists_edge_overcategoryVertex {C : SSet.{u}} [C.Quasicategory] {a b x : C _⦋0⦌}
    {f : Edge a x} {g : Edge b x} {h : Edge a b} (w : homMk h ≫ homMk g = homMk f) :
    ∃ e : Edge (overcategoryVertex f) (overcategoryVertex g),
      AreHomotopic (SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection _)).edge :
        (Δ[1] : SSet.{u}) ⟶ C) (SSet.yonedaEquiv.symm h.edge) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨k, hk⟩ := exists_sourceHom_eq (homMk h) w
  obtain ⟨e, rfl⟩ : ∃ e : Edge (overcategoryVertex f) (overcategoryVertex g), homMk e = k :=
    exists_edge_of_homotopyCategory_hom k
  refine ⟨e, areHomotopic_of_commSq ((Over.forget _).mapIso (overIso f))
    ((Over.forget _).mapIso (overIso g)) ?_⟩
  have he : sourceHom (homMk e) = (overIso f).inv.left ≫
      homMk (e.map (simplicialOvercategoryProjection _)) ≫ (overIso g).hom.left := by
    change ((overIso f).inv ≫ (overHomotopyFunctor x).map (homMk e) ≫ (overIso g).hom).left = _
    rw [overHomotopyFunctor_map_homMk]
    rfl
  rw [← hk, he]
  change _ = (overIso f).hom.left ≫ _
  rw [← Category.assoc, ← Over.comp_left, Iso.hom_inv_id]
  exact (Category.id_comp _).symm

/-- **Effective epimorphisms are extremal.** If an effective epimorphism factors through a
monomorphism `m`, then `m` is an equivalence. -/
theorem IsEffectiveEpimorphism.isIso_of_isTruncatedMorphism {C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {a b M : C _⦋0⦌} {f : Edge a b} (hf : IsEffectiveEpimorphism f) {m : Edge M b}
    (hm : IsTruncatedMorphism (-1) m) (s : HomotopyCategory.mk a ⟶ HomotopyCategory.mk M)
    (hs : s ≫ homMk m = homMk f) : IsIso (homMk m) := by
  let : (simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨s, rfl⟩ := exists_edge_of_homotopyCategory_hom s
  obtain ⟨e, he⟩ := exists_edge_overcategoryVertex (f := f) (g := Edge.id b) (h := f) (by
    rw [HomotopyCategory.homMk_id, Category.comp_id])
  obtain ⟨g, -⟩ := exists_edge_overcategoryVertex hs
  have hm' := (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) m).1 hm
  have he' : IsEffectiveEpimorphism e :=
    (isEffectiveEpimorphism_iff_map_sliceProjection _ hColim e).2
    ((isEffectiveEpimorphism_iff_of_areHomotopic he).2 hf)
  obtain ⟨t⟩ := he'.nonempty_edge_of_isTruncatedObject hm' ⟨g⟩
  have hsub := subterminalHom_subsingleton hm'
  have hfin := isFinal_overcategoryVertex_id b
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hfin)).isTerminal_homotopyCategory
  let i : HomotopyCategory.mk (overcategoryVertex m) ≅
      HomotopyCategory.mk (overcategoryVertex (Edge.id b)) :=
    ⟨hterm.from _, homMk t, (hsub _).elim _ _, hterm.hom_ext _ _⟩
  let j := (overIso m).symm ≪≫ (overHomotopyFunctor b).mapIso i ≪≫ overIso (Edge.id b)
  have hj : homMk m = j.hom.left := by
    have := Over.w j.hom
    simp only [Over.mk_hom, HomotopyCategory.homMk_id] at this
    exact (this.symm.trans (Category.comp_id _))
  rw [hj]
  infer_instance

/-- The definition of `n`-connective morphisms for `0 ≤ n ≤ ∞`, unfolded. -/
theorem isNConnective_coe_iff {C : SSet.{u}} {x y : C _⦋0⦌} (s : Edge x y)
    (n : WithTop ℕ) : IsNConnective (n : WithBot (WithTop ℕ)) s ↔ IsEffectiveEpimorphism s ∧
      ∀ k : ℕ, (k : WithTop ℕ) < n → HasTrivialHomotopyGroup (overcategoryVertex s) k :=
  Iff.rfl

/-! ### The ambient quasicategory -/

/-- The exactness properties of an ∞-topos which enter the comparison of connectivity with
diagonals and base change. -/
structure ConnectivityAmbient (C : SSet.{u}) : Prop where
  /-- `C` is a quasicategory. -/
  quasicategory : C.Quasicategory
  /-- `C` has pullbacks. -/
  isCartesianFibration : IsCartesianFibration (arrowEndpoint C 1)
  /-- `C` has a final object. -/
  exists_isFinal : ∃ t, IsFinal C t
  /-- `C` has finite limits. -/
  exists_isLimitDiagram (K : SSet.{u}) [K.Finite] (d : K ⟶ C) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C, simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q
  /-- `C` has colimits of simplicial objects. -/
  exists_isInfinityColimit (p : (simplexCategoryNerve.{u}).op ⟶ C) : ∃ c, IsInfinityColimit p c
  /-- Colimits of simplicial objects in `C` are universal. -/
  hasUniversalColimitsOfShape : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C
  /-- Epimorphisms for discrete targets are effective epimorphisms. -/
  isEffectiveEpimorphism_of_injective {a b : C _⦋0⦌} (f : Edge a b)
    (h : ∀ T : C _⦋0⦌, IsTruncatedObject 0 T → Function.Injective
      fun φ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk T ↦ homMk f ≫ φ) :
    IsEffectiveEpimorphism f

section ConstantSpheres

variable {C : SSet.{u}}

/-- **Homotopy groups and constant spheres.** Let `v` be an object of the slice `C_{/y}`, and let
`v → v ^ Sⁿ` be the constant spheres, for a sphere cotensor in `C_{/y}`. The homotopy group of `v`
in degree `n` is trivial if and only if the constant spheres are an effective epimorphism. -/
theorem ConnectivityAmbient.hasTrivialHomotopyGroup_iff (hC : ConnectivityAmbient C) {y : C _⦋0⦌}
    {n : ℕ} {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q) :
    HasTrivialHomotopyGroup v n ↔
      IsEffectiveEpimorphism (h.apexEdge.map (simplicialOvercategoryProjection _)) := by
  let := hC.quasicategory
  obtain ⟨t, ht⟩ := hC.exists_isFinal
  refine ⟨fun hv ↦ hC.isEffectiveEpimorphism_of_injective _ fun T hT ↦
    hv.injective_constantSpheres_comp hC.isCartesianFibration ht h.inr_comp_target hlim h hT,
    fun hd ↦ ?_⟩
  let D := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  let ev := sphereEvaluation q h.inr_comp_target
  have hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q :=
    yonedaEquiv_symm_sphereEvaluation_edge q h.inr_comp_target
  have hs : homMk h.apexEdge ≫ homMk ev = 𝟙 _ := h.homMk_apexEdge_comp
    (LeanFormalizations.Quasicategories.boundaryLastVertex n) (hev.trans (Category.assoc _ _ _))
  obtain ⟨e, he⟩ := exists_edge_overcategoryVertex (f := Edge.id v) (g := ev) (h := h.apexEdge)
    (hs.trans (HomotopyCategory.homMk_id _).symm)
  refine hasTrivialHomotopyGroup_of_forall_isIso
    (isCartesianFibration_arrowTarget_simplicialOvercategory hC.isCartesianFibration y)
    h.inr_comp_target hlim hev (homMk e) fun M m hm ⟨s, hs⟩ ↦ ?_
  let π' := simplicialOvercategoryProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ D)
  have he' : IsEffectiveEpimorphism ((e.map π').map π) :=
    (isEffectiveEpimorphism_iff_of_areHomotopic (by
      have := he.comp_right π
      rwa [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at this)).2 hd
  have hiso := he'.isIso_of_isTruncatedMorphism hC.exists_isInfinityColimit
    ((hπ.isTruncatedMorphism_map_iff (-1) _).1 hm)
    ((mapHomotopyCategory π).map ((mapHomotopyCategory π').map s)) (by
      have := congrArg (fun k ↦ (mapHomotopyCategory π).map ((mapHomotopyCategory π').map k)) hs
      exact (((mapHomotopyCategory π).map_comp _ _).symm.trans
        (congrArg (mapHomotopyCategory π).map ((mapHomotopyCategory π').map_comp _ _).symm)).trans
          this)
  rw [← isTruncatedMorphism_neg_two_iff_isIso, ← hπ.isTruncatedMorphism_map_iff] at hiso
  exact (isTruncatedMorphism_neg_two_iff_isIso _).1 hiso

private theorem isEffectiveEpimorphism_iff_of_edge_eq [C.Quasicategory] {a b a' b' : C _⦋0⦌}
    {f : Edge a b} {f' : Edge a' b'} (h : f.edge = f'.edge) :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism f' :=
  isEffectiveEpimorphism_iff_of_areHomotopic (h ▸ AreHomotopic.refl _)

/-- Limits of finite diagrams exist in the slices. -/
theorem ConnectivityAmbient.exists_isLimitDiagram_overcategory (hC : ConnectivityAmbient C)
    (y : C _⦋0⦌) (K : SSet.{u}) [K.Finite]
    (d : K ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory _,
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q := by
  have : (simplicialJoin K (Δ[0] : SSet.{u})).Finite := finite_rightCone K
  obtain ⟨r, hr, hlim⟩ := hC.exists_isLimitDiagram _ (overcategoryJoinDiagram _ d)
  obtain ⟨q, hq, -, hq'⟩ := exists_limitDiagram_overcategory _ d hr hlim
  exact ⟨q, hq, hq'⟩

variable {y : C _⦋0⦌}

/-- The constant maps of two weakly equivalent shapes agree. -/
private theorem areHomotopic_map_apexEdge [C.Quasicategory] {S S' : SSet.{u}}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {q' : simplicialJoin (Δ[0] : SSet.{u}) S' ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ' : simplicialJoin (Δ[1] : SSet.{u}) S' ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q)
    (h' : IsConstantConeMorphism v q' κ') (hlim' : IsLimitDiagram q') (g : S' ⟶ S)
    (hg : simplicialGeometricWeakEquivalences g) :
    AreHomotopic (SSet.yonedaEquiv.symm (h.apexEdge.map (simplicialOvercategoryProjection _)).edge)
      (SSet.yonedaEquiv.symm (h'.apexEdge.map (simplicialOvercategoryProjection _)).edge) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hh := ((h.precomp g).areHomotopic_apexEdge h'
    (hlim.precomp_of_weakEquivalence h.inr_comp_target g hg) hlim').comp_right
      (simplicialOvercategoryProjection _)
  rw [h.precomp_apexEdge_edge, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hh
  exact hh

variable {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
  {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}

/-- **Constant maps for the interval boundary.** The constant map `v → v ^ ∂Δ¹` is equivalent to the
diagonal of `v`. -/
theorem IsConstantConeMorphism.areHomotopic_diagonal [C.Quasicategory]
    {q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[0 + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ' : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[0 + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h' : IsConstantConeMorphism v q' κ') (hlim' : IsLimitDiagram q')
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q) :
    AreHomotopic (SSet.yonedaEquiv.symm (h'.apexEdge.map (simplicialOvercategoryProjection _)).edge)
      (SSet.yonedaEquiv.symm (h.apexEdge.map (simplicialOvercategoryProjection _)).edge) :=
  areHomotopic_map_apexEdge h' hlim' h hlim twoPointsBoundaryIso.hom
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- **Constant spheres and the diagonal.** Let `δ` be the diagonal of `v`, as a morphism of `C`. The
constant map `v → v ^ Sⁿ⁺¹` is equivalent, as a morphism of `C`, to the constant map `δ → δ ^ Sⁿ` in
the slice over the target of `δ`. -/
theorem IsConstantConeMorphism.exists_constantSpheres_diagonal [C.Quasicategory]
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q) {n : ℕ}
    {q₁ : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ₁ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h₁ : IsConstantConeMorphism v q₁ κ₁) (hlim₁ : IsLimitDiagram q₁) :
    ∃ (q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory _)
      (κ' : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory _)
      (h' : IsConstantConeMorphism
        (overcategoryVertex (h.apexEdge.map (simplicialOvercategoryProjection _))) q' κ'),
      IsLimitDiagram q' ∧
        AreHomotopic
          (SSet.yonedaEquiv.symm (h₁.apexEdge.map (simplicialOvercategoryProjection _)).edge)
          (SSet.yonedaEquiv.symm (h'.apexEdge.map (simplicialOvercategoryProjection _)).edge) := by
  let D := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  have hg := weakEquivalence_joinTwoPointsToSphere.{u} n
  obtain ⟨q', κ', h', R, ρ, hρ, hlim', hR, hedge⟩ := h.exists_iterated hlim
    ⟨_, (h₁.precomp (joinTwoPointsToSphere.{u} n)).inr_comp_target,
      hlim₁.precomp_of_weakEquivalence h₁.inr_comp_target _ hg⟩
  -- Compare the slice over the target of the diagonal with a slice of `C`.
  let P := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)
  let Ψ := pointSliceMap π P
  have hΨ : trivialKanFibrations Ψ := hπ.trivialKanFibrations_pointSliceMap P
  let : (simplicialOvercategory (SSet.const P : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) P) :
    (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory := quasicategory_simplicialOvercategory _
  have hΨv : Ψ.app (op ⦋0⦌) (overcategoryVertex h.apexEdge) =
      overcategoryVertex (h.apexEdge.map π) :=
    pointSliceMap_overcategoryVertex π h.apexEdge
  have h'' := h'.comp Ψ
  rw [hΨv] at h''
  refine ⟨_, _, h'', (isLimitDiagram_comp_iff_of_categoricalEquivalences (by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hΨ
    exact categoricalEquivalence_of_rlp_monomorphisms hΨ) _).2 hlim', ?_⟩
  refine (areHomotopic_map_apexEdge h₁ hlim₁ hρ hR _ hg).trans ?_
  suffices he : (hρ.apexEdge.map π).edge = (h''.apexEdge.map
      (simplicialOvercategoryProjection _)).edge from he ▸ AreHomotopic.refl _
  apply SSet.yonedaEquiv.symm.injective
  have e₁ := SSet.yonedaEquiv_symm_comp hρ.apexEdge.edge π
  have e₂ := SSet.yonedaEquiv_symm_comp h''.apexEdge.edge
    (simplicialOvercategoryProjection (SSet.const (π.app (op ⦋0⦌) P) : (Δ[0] : SSet.{u}) ⟶ C))
  refine e₁.symm.trans (Eq.trans ?_ e₂)
  rw [← hedge, h''.yonedaEquiv_symm_apexEdge_edge, h'.yonedaEquiv_symm_apexEdge_edge]
  simp only [Category.assoc]
  exact congrArg (fun f ↦ simplicialJoinInl (Δ[1] : SSet.{u}) _ ≫ κ' ≫ f)
    (pointSliceMap_projection π P).symm

/-- **Path components and the diagonal.** The homotopy group of `v` in degree `0` is trivial if and
only if the diagonal of `v` is an effective epimorphism. -/
theorem ConnectivityAmbient.hasTrivialHomotopyGroup_zero_iff (hC : ConnectivityAmbient C)
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q) :
    HasTrivialHomotopyGroup v 0 ↔
      IsEffectiveEpimorphism (h.apexEdge.map (simplicialOvercategoryProjection _)) := by
  let := hC.quasicategory
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q', hq', hlim'⟩ := hC.exists_isLimitDiagram_overcategory y (∂Δ[0 + 1] : SSet.{u})
    (SSet.const v)
  obtain ⟨κ', h'⟩ := hlim'.exists_isConstantConeMorphism hq'
  rw [hC.hasTrivialHomotopyGroup_iff h' hlim']
  exact isEffectiveEpimorphism_iff_of_areHomotopic (h'.areHomotopic_diagonal hlim' h hlim)

/-- **Higher homotopy groups and the diagonal.** The homotopy group of `v` in degree `n + 1` is
trivial if and only if the homotopy group of its diagonal in degree `n` is trivial. -/
theorem ConnectivityAmbient.hasTrivialHomotopyGroup_succ_iff (hC : ConnectivityAmbient C)
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q) (n : ℕ) :
    HasTrivialHomotopyGroup v (n + 1) ↔ HasTrivialHomotopyGroup
      (overcategoryVertex (h.apexEdge.map (simplicialOvercategoryProjection _))) n := by
  let := hC.quasicategory
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q₁, hq₁, hlim₁⟩ := hC.exists_isLimitDiagram_overcategory y (∂Δ[n + 1 + 1] : SSet.{u})
    (SSet.const v)
  obtain ⟨κ₁, h₁⟩ := hlim₁.exists_isConstantConeMorphism hq₁
  obtain ⟨q', κ', h', hlim', hh⟩ := h.exists_constantSpheres_diagonal hlim h₁ hlim₁
  rw [hC.hasTrivialHomotopyGroup_iff h₁ hlim₁, hC.hasTrivialHomotopyGroup_iff h' hlim']
  exact isEffectiveEpimorphism_iff_of_areHomotopic hh

/-- **HTT Proposition 6.5.1.18**, for finite degrees. Let `s : x → y` be a morphism with diagonal
`δ : x → x ×_y x`. Then `s` is `(m + 1)`-connective if and only if `s` is an effective epimorphism
and `δ` is `m`-connective. -/
theorem ConnectivityAmbient.isNConnective_succ_iff (hC : ConnectivityAmbient C) {x : C _⦋0⦌}
    {s : Edge x y} (h : IsConstantConeMorphism (overcategoryVertex s) q κ)
    (hlim : IsLimitDiagram q) (m : ℕ) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) s ↔
      IsEffectiveEpimorphism s ∧ IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (h.apexEdge.map (simplicialOvercategoryProjection _)) := by
  constructor
  · rintro ⟨hs, hs'⟩
    refine ⟨hs,
      (hC.hasTrivialHomotopyGroup_zero_iff h hlim).1 (hs' 0 (by exact_mod_cast m.succ_pos)),
      fun k hk ↦ (hC.hasTrivialHomotopyGroup_succ_iff h hlim k).1 (hs' (k + 1) ?_)⟩
    exact_mod_cast Nat.succ_lt_succ (by exact_mod_cast hk)
  · rintro ⟨hs, hδ, hδ'⟩
    refine ⟨hs, fun k hk ↦ ?_⟩
    cases k with
    | zero => exact (hC.hasTrivialHomotopyGroup_zero_iff h hlim).2 hδ
    | succ k =>
      refine (hC.hasTrivialHomotopyGroup_succ_iff h hlim k).2 (hδ' k ?_)
      exact_mod_cast Nat.lt_of_succ_lt_succ (by exact_mod_cast hk)

end ConstantSpheres

end

end HigherToposTheory
