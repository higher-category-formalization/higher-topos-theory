module

public import HigherToposTheory.Chapter3.ColorFiberMarkedAnodyne
public import HigherToposTheory.Chapter3.LeftCofinalCartesianBaseChange
public import HigherToposTheory.Chapter3.MarkedAnodyneReplacement
public import HigherToposTheory.Chapter3.MarkedStraighteningFibers
public import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
public import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
public import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Restricting Cartesian fibrations over a left cone to its base

[HTT Proposition 3.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=236)
(April 9, 2017, printed p. 218), conditions (2) and (3). Let `p : X̄ ⟶ K◁` be a
Cartesian fibration and `X = X̄ ×_{K◁} K` its restriction to the base of the left
cone. For the natural markings, the inclusion `X♮ ⊆ X̄♮` is a Cartesian
equivalence over `K◁` if and only if it is a Cartesian equivalence over the
point.

The proof follows the printed argument. Factor `X♮ ⟶ (K◁)♯` as a marked anodyne
map `i : X♮ ⟶ Y♮` followed by a Cartesian fibration, and lift `X♮ ⊆ X̄♮` through
`i` to a map `q` of Cartesian fibrations over `K◁`. Restricted to `K`, the
pullback of `i` is still marked anodyne (`markedAnodyne_baseChangeTotal_leftConeBase`)
and the restricted inclusion is an isomorphism, so `q` is a Cartesian
equivalence over `K` and hence an equivalence on every vertex fiber over `K`.
At the cone point, Lemma 3.3.4.1 compares the fiber with the total space on
both sides, because the cone point is left cofinal in `K◁`.
-/

public section

open CategoryTheory Limits MorphismProperty SSet Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

private theorem iff_of_square' {C : Type*} [Category* C]
    (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    {A B C' D : C} {f : A ⟶ B} {g : C' ⟶ D} {l : A ⟶ C'} {r : B ⟶ D}
    (hl : W l) (hr : W r) (h : f ≫ r = l ≫ g) :
    W f ↔ W g := by
  constructor
  · intro hf
    exact W.of_precomp _ _ hl (h ▸ W.comp_mem _ _ hf hr)
  · intro hg
    exact W.of_postcomp _ _ hr (h.symm ▸ W.comp_mem _ _ hl hg)

private theorem absolute_of_isIso {A B : MarkedSSet.{u}} (f : A ⟶ B) [IsIso f] :
    absoluteCartesianEquivalences f :=
  isCartesianEquivalence_of_isIso (overPointFunctor.map f)

/-- Every object of the marked slice admits a marked anodyne map to a naturally
marked Cartesian fibration over the same base. -/
theorem exists_markedAnodyne_to_natural {S : SSet.{u}} (A : MarkedSSetOver S) :
    ∃ (Z : SSet.{u}) (j : Z ⟶ S) (hj : IsCartesianFibration j)
      (i : A ⟶ MarkedSSetOver.mk (natural j hj) j), markedAnodyne i.left := by
  let Y := (markedAnodyneReplacement S).obj A
  obtain ⟨hj, hY⟩ := markedAnodyneReplacement_exists_eq_natural A
  have hid : (eqToHom hY).hom = 𝟙 Y.left.obj := by
    change forget.map (eqToHom hY) = _
    rw [eqToHom_map]
    rfl
  let e : Y ≅ MarkedSSetOver.mk (natural Y.hom.hom hj) Y.hom.hom :=
    Over.isoMk (eqToIso hY) (by
      apply hom_ext
      change (eqToHom hY).hom ≫ Y.hom.hom = Y.hom.hom
      exact (congrArg (· ≫ Y.hom.hom) hid).trans (Category.id_comp _))
  exact ⟨_, _, hj, (markedAnodyneReplacementUnit S).app A ≫ e.hom,
    markedAnodyne.comp_mem _ _ (markedAnodyneReplacementUnit_markedAnodyne A)
      (markedAnodyne.of_isIso _)⟩

/-- The marked slice pullback of a naturally marked Cartesian fibration is the
naturally marked strict pullback. -/
def pullbackNaturalIso {Z S T : SSet.{u}} (j : Z ⟶ S) (hj : IsCartesianFibration j) (g : T ⟶ S) :
    (Over.pullback (sharp.map g)).obj (MarkedSSetOver.mk (natural j hj) j) ≅
      MarkedSSetOver.mk (natural (pullback.snd j g)
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback j g) hj))
        (pullback.snd j g) :=
  Over.isoMk (isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback j g) hj).isoPullback.symm
    (isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback j g) hj).isoPullback_inv_snd

theorem isCartesianFibrant_pullback_natural {Z S T : SSet.{u}} (j : Z ⟶ S)
    (hj : IsCartesianFibration j) (g : T ⟶ S) :
    IsCartesianFibrant ((Over.pullback (sharp.map g)).obj (MarkedSSetOver.mk (natural j hj) j)) :=
  (isCartesianFibrant_natural _ _).of_iso (pullbackNaturalIso j hj g)

/-- The first projection of the marked slice pullback of a naturally marked
Cartesian fibration is an absolute Cartesian equivalence exactly when the natural
base-change map of the strict pullback is one. -/
theorem absoluteCartesianEquivalences_pullback_fst_natural_iff {Z S T : SSet.{u}} (j : Z ⟶ S)
    (hj : IsCartesianFibration j) (g : T ⟶ S) :
    absoluteCartesianEquivalences (pullback.fst (naturalHom j hj) (sharp.map g)) ↔
      absoluteCartesianEquivalences (naturalBaseChangeMap (IsPullback.of_hasPullback j g) hj) := by
  let h := isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback j g) hj
  rw [← h.isoPullback_hom_fst]
  exact ⟨fun hf ↦ absoluteCartesianEquivalences.comp_mem _ _ (absolute_of_isIso _) hf,
    fun hc ↦ absoluteCartesianEquivalences.of_precomp _ _ (absolute_of_isIso _) hc⟩

/-- Every vertex of a left cone is the cone point or comes from the base. -/
theorem leftCone_vertex_cases (K : SSet.{u}) (v : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone K) :
    v = simplicialLeftConePoint.app K ∨
      ∃ s : (Δ[0] : SSet.{u}) ⟶ K, s ≫ simplicialLeftConeDiagram.app K = v := by
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) K (SSet.yonedaEquiv v) with
    ⟨x, hx⟩ | ⟨x, hx⟩
  · left
    have hx' : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.obj₀Equiv.injective
        (Subsingleton.elim (h := inferInstanceAs (Subsingleton (Fin 1))) _ _)
    apply SSet.yonedaEquiv.injective
    subst hx'
    exact hx.symm
  · right
    refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx

/-- Pullback along the base inclusion of a left cone keeps marked anodyne maps of
the marked slice marked anodyne. -/
theorem markedAnodyne_pullback_map_leftConeBase (K : SSet.{u})
    {A Y : MarkedSSetOver (simplicialLeftCone K)} (i : A ⟶ Y) (hi : markedAnodyne i.left) :
    markedAnodyne ((Over.pullback (sharp.map (simplicialLeftConeDiagram.app K))).map i).left := by
  have key : ∀ (a : A.left ⟶ sharp.obj (simplicialLeftCone K)) (ha : i.left ≫ Y.hom = a),
      markedAnodyne ((Over.pullback (sharp.map (simplicialLeftConeDiagram.app K))).map
        (Over.homMk i.left ha : Over.mk a ⟶ Y)).left := by
    rintro a rfl
    exact markedAnodyne_baseChangeTotal_leftConeBase K hi Y.hom
  exact key A.hom (Over.w i)

section LeftCone

variable {K Xb : SSet.{u}} (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)

include hp in
/-- The restriction `X = X̄ ×_{K◁} K` of a Cartesian fibration over a left cone
to the base `K`, as a Cartesian fibration over `K`. -/
theorem isCartesianFibration_leftConeRestriction :
    IsCartesianFibration (pullback.snd p (simplicialLeftConeDiagram.app K)) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp

/-- The inclusion `X♮ ⊆ X̄♮` of the naturally marked restriction to the base of
the left cone, as a map of marked simplicial sets over `K◁`. -/
@[expose] def leftConeRestrictionInclusion :
    MarkedSSetOver.mk (natural (pullback.snd p (simplicialLeftConeDiagram.app K))
        (isCartesianFibration_leftConeRestriction p hp))
        (pullback.snd p (simplicialLeftConeDiagram.app K) ≫ simplicialLeftConeDiagram.app K) ⟶
      MarkedSSetOver.mk (natural p hp) p :=
  Over.homMk (naturalBaseChangeMap (IsPullback.of_hasPullback p _) hp) (hom_ext pullback.condition)

private theorem mono_sharp_leftConeDiagram :
    Mono (sharp.map (simplicialLeftConeDiagram.app K)) := by
  have : Mono (simplicialLeftConeDiagram.app K) :=
    (isPullback_simplicialJoinInr_color (Δ[0] : SSet.{u}) K).mono_fst_of_mono
  exact (forget.{u}).mono_of_mono_map (by
    change Mono (simplicialLeftConeDiagram.app K); infer_instance)

/-- Restricted to the base of the cone, the inclusion `X♮ ⊆ X̄♮` becomes an
isomorphism over `K`. -/
theorem isIso_pullback_map_leftConeRestrictionInclusion :
    IsIso ((Over.pullback (sharp.map (simplicialLeftConeDiagram.app K))).map
      (leftConeRestrictionInclusion p hp)) := by
  let ι : K ⟶ simplicialLeftCone K := simplicialLeftConeDiagram.app K
  have : Mono (sharp.map ι) := mono_sharp_leftConeDiagram
  let hX := isCartesianFibration_leftConeRestriction p hp
  let f := leftConeRestrictionInclusion p hp
  let A := MarkedSSetOver.mk (natural (pullback.snd p ι) hX) (pullback.snd p ι ≫ ι)
  let B := MarkedSSetOver.mk (natural p hp) p
  let h : IsPullback f.left (naturalHom (pullback.snd p ι) hX) B.hom (sharp.map ι) :=
    isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback p ι) hp
  have hA : naturalHom (pullback.snd p ι) hX ≫ sharp.map ι = A.hom := hom_ext rfl
  have : IsIso (pullback.fst A.hom (sharp.map ι)) :=
    isIso_pullback_fst_of_factor A.hom _ (sharp.map ι) hA
  let k : pullback A.hom (sharp.map ι) ⟶ pullback B.hom (sharp.map ι) :=
    ((Over.pullback (sharp.map ι)).map f).left
  have k₁ : k ≫ pullback.fst B.hom (sharp.map ι) = pullback.fst A.hom (sharp.map ι) ≫ f.left := by
    simp only [k, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have k₂ : k ≫ pullback.snd B.hom (sharp.map ι) = pullback.snd A.hom (sharp.map ι) := by
    simp only [k, Over.pullback_map_left]
    exact pullback.lift_snd _ _ _
  have heq : k = pullback.fst A.hom (sharp.map ι) ≫ h.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [k₁, Category.assoc, h.isoPullback_hom_fst]
    · rw [k₂, Category.assoc, h.isoPullback_hom_snd, ← cancel_mono (sharp.map ι),
        Category.assoc, hA, pullback.condition]
  have : IsIso k := by
    rw [heq]; infer_instance
  have : IsIso ((Over.forget (sharp.obj K)).map ((Over.pullback (sharp.map ι)).map f)) := this
  exact isIso_of_reflects_iso _ (Over.forget (sharp.obj K))

/-- **HTT Proposition 3.3.4.2**, (2) ⇔ (3). For a Cartesian fibration
`p : X̄ ⟶ K◁` with restriction `X = X̄ ×_{K◁} K`, the inclusion `X♮ ⊆ X̄♮` is a
Cartesian equivalence in `(Set⁺_Δ)/K◁` if and only if it is a Cartesian
equivalence in `Set⁺_Δ`. -/
theorem isCartesianEquivalence_leftConeRestrictionInclusion_iff :
    IsCartesianEquivalence (leftConeRestrictionInclusion p hp) ↔
      absoluteCartesianEquivalences
        (naturalBaseChangeMap (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)) hp) := by
  let ι := simplicialLeftConeDiagram.app K
  let f := leftConeRestrictionInclusion p hp
  let B := MarkedSSetOver.mk (natural p hp) p
  obtain ⟨Z, j, hj, i, hi⟩ := exists_markedAnodyne_to_natural
    (MarkedSSetOver.mk (natural (pullback.snd p ι) (isCartesianFibration_leftConeRestriction p hp))
      (pullback.snd p ι ≫ ι))
  let Y := MarkedSSetOver.mk (natural j hj) j
  have hiCE : IsCartesianEquivalence i := isCartesianEquivalence_of_markedAnodyne i hi
  obtain ⟨q, hq⟩ := isCartesianFibrant_natural p hp i (markedAnodyne_le_cofibrations _ hi) hiCE f
  have h2 : IsCartesianEquivalence f ↔ IsCartesianEquivalence q := by
    rw [← hq]
    exact ⟨fun h ↦ (cartesianEquivalences _).of_precomp _ _ hiCE h,
      fun h ↦ (cartesianEquivalences _).comp_mem _ _ hiCE h⟩
  have habs_i : absoluteCartesianEquivalences i.left :=
    absoluteCartesianEquivalences_of_markedAnodyne _ hi
  have h3 : absoluteCartesianEquivalences
      (naturalBaseChangeMap (IsPullback.of_hasPullback p ι) hp) ↔
        absoluteCartesianEquivalences q.left := by
    have : naturalBaseChangeMap (IsPullback.of_hasPullback p ι) hp = i.left ≫ q.left :=
      (congrArg Over.Hom.left hq).symm
    rw [this]
    exact ⟨fun h ↦ absoluteCartesianEquivalences.of_precomp _ _ habs_i h,
      fun h ↦ absoluteCartesianEquivalences.comp_mem _ _ habs_i h⟩
  have hY : IsCartesianFibrant Y := isCartesianFibrant_natural j hj
  have hB : IsCartesianFibrant B := isCartesianFibrant_natural p hp
  -- The cone point: Lemma 3.3.4.1 on both sides.
  have hcone : absoluteCartesianEquivalences
      ((Over.pullback (sharp.map (simplicialLeftConePoint.app K))).map q).left ↔
        absoluteCartesianEquivalences q.left := by
    let v := simplicialLeftConePoint.app K
    have hcof : IsLeftCofinal v :=
      isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point K)
    have hl := (absoluteCartesianEquivalences_pullback_fst_natural_iff j hj v).2
      (absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal
        (IsPullback.of_hasPullback j v) hj hcof)
    have hr := (absoluteCartesianEquivalences_pullback_fst_natural_iff p hp v).2
      (absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal
        (IsPullback.of_hasPullback p v) hp hcof)
    exact iff_of_square' absoluteCartesianEquivalences hl hr (by
      simp only [Over.pullback_map_left]
      exact pullback.lift_fst _ _ _)
  -- Vertices of the base: the restriction of `q` to `K` is a Cartesian equivalence.
  have hbase : ∀ s : (Δ[0] : SSet.{u}) ⟶ K, absoluteCartesianEquivalences
      ((Over.pullback (sharp.map (s ≫ ι))).map q).left := by
    let P := Over.pullback (sharp.map ι)
    have hPi : IsCartesianEquivalence (P.map i) :=
      isCartesianEquivalence_of_markedAnodyne _ (markedAnodyne_pullback_map_leftConeBase K i hi)
    have : IsIso (P.map f) := isIso_pullback_map_leftConeRestrictionInclusion p hp
    have hPf : IsCartesianEquivalence (P.map f) := isCartesianEquivalence_of_isIso _
    have hPq : IsCartesianEquivalence (P.map q) := by
      rw [← hq, P.map_comp] at hPf
      exact (cartesianEquivalences _).of_precomp _ _ hPi hPf
    have hfib := (cartesianEquivalence_iff_absoluteCartesianEquivalences_vertexFibers
      (isCartesianFibrant_pullback_natural j hj ι) (isCartesianFibrant_pullback_natural p hp ι)
      (P.map q)).1 hPq
    intro s
    let E := Over.pullbackComp (sharp.map s) (sharp.map ι)
    have hnat := E.hom.naturality q
    rw [Functor.map_comp]
    exact (iff_of_square' absoluteCartesianEquivalences (absolute_of_isIso (E.hom.app Y).left)
      (absolute_of_isIso (E.hom.app B).left) (congrArg Over.Hom.left hnat)).2 (hfib s)
  rw [h2, h3, cartesianEquivalence_iff_absoluteCartesianEquivalences_vertexFibers hY hB]
  constructor
  · intro h
    exact hcone.1 (h _)
  · intro h v
    rcases leftCone_vertex_cases K v with rfl | ⟨s, rfl⟩
    · exact hcone.2 h
    · exact hbase s

end LeftCone

end

end HigherToposTheory.MarkedSSet
