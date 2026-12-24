module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

import all HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.KanPullbackCospans
import all LeanFormalizations.Quasicategories.RelativeMappingSpacePullbacks
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# Mapping spaces in slices as homotopy fibres

Let `C` be an ∞-category, `f : c ⟶ d` and `k : x ⟶ d`. The mapping space `Map_{C/d}(k, f)` is the
homotopy fibre over `k` of the map `Map_C(x, c) ⟶ Map_C(x, d)` given by composition with `f`. This
is the dual of
[HTT Lemma 5.5.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=507), and it is used in
HTT Remark 6.3.5.2 to describe spaces of sections.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse leftJoinExtensions
  leftJoinExtensionsProjection leftJoinExtensionsRestrictTo toKanHomotopyCategory
  rightMappingSpaceMapTo rightMappingSpaceOverEdge rightMappingSpaceOverEdgeToSource
  rightMappingSpaceOverEdgeToTarget rightMappingSpaceVertexEquiv coneFiberRestrictTo
  hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

local notation "Map" => LeanFormalizations.Quasicategories.rightMappingSpace

private theorem vertexEquiv_symm_fst {x d : C _⦋0⦌} (k : Edge x d) :
    (pullback.fst (leftJoinExtensionsProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.const x)).app (op ⦋0⦌) ((rightMappingSpaceVertexEquiv x d).symm k) =
      sharedOvercategoryVertex k := by
  have h := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv_edge x d
    ((rightMappingSpaceVertexEquiv x d).symm k)
  rw [Equiv.apply_symm_apply] at h
  apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv _ ⦋0⦌).injective
  apply Subtype.ext
  rw [sharedOvercategoryVertex_simplexEquiv_val, h, Equiv.symm_apply_apply]
  exact (Iso.hom_inv_id_assoc _ _).symm

private theorem mapTo_comp_fst {X Y : SSet.{u}} (F : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (hx : F.app (op ⦋0⦌) x = x') (hy : F.app (op ⦋0⦌) y = y') :
    rightMappingSpaceMapTo F x y hx hy ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ postcompTo F (by rw [SSet.const_comp, hy]) := by
  subst hx hy
  rw [rightMappingSpaceMapTo, eqToHom_refl, Category.comp_id]
  exact (LeanFormalizations.Quasicategories.mappingProjection_postcomp F x y).symm

private abbrev coneFiber {K : SSet.{u}} (p : K ⟶ C) (x : C _⦋0⦌) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

private theorem isPullback_coneFiberRestrictTo {K L : SSet.{u}} {q : L ⟶ C} {p : K ⟶ C} (i : K ⟶ L)
    (h : i ≫ q = p) (x : C _⦋0⦌) :
    IsPullback (pullback.fst (leftJoinExtensionsProjection q) (SSet.const x : Δ[0] ⟶ C))
      (coneFiberRestrictTo i h x) (leftJoinExtensionsRestrictTo i h)
      (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x)) := by
  refine IsPullback.of_bot ?_
    (LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst _ _ _).symm
    (IsPullback.of_hasPullback _ _)
  rw [LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd,
    LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_projection]
  exact IsPullback.of_hasPullback _ _

private theorem exists_isPullback_coneFiber {x c d : C _⦋0⦌} (f : Edge c d) (k : Edge x d)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const d)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const c)
    (κ : (coneFiber (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) x) _⦋0⦌)
    (hκ : (pullback.fst (leftJoinExtensionsProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.const x)).app (op ⦋0⦌) κ = sharedOvercategoryVertex k) :
    ∃ θ : coneFiber (SSet.const (sharedOvercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _)
          (sharedOvercategoryVertex k) ⟶ coneFiber (SSet.yonedaEquiv.symm f.edge) x,
      IsPullback θ (stdSimplex.isTerminalObj₀.from _) (coneFiberRestrictTo _ h₀ x) (SSet.const κ) ∧
      θ ≫ coneFiberRestrictTo _ h₁ x ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        postcompTo (leftJoinExtensionsProjection _)
          (by rw [SSet.const_comp, sharedOvercategoryVertex_projection]) := by
  obtain ⟨Ψ, hΨi, hΨ₀, hΨ₁⟩ := exists_sliceOverEdge f
  let P := pullback.fst (leftJoinExtensionsProjection
    (SSet.const (sharedOvercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _))
    (SSet.const (sharedOvercategoryVertex k) : (Δ[0] : SSet.{u}) ⟶ _)
  let Q := pullback.snd (leftJoinExtensionsProjection
    (SSet.const (sharedOvercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _))
    (SSet.const (sharedOvercategoryVertex k) : (Δ[0] : SSet.{u}) ⟶ _)
  have hPQ : P ≫ leftJoinExtensionsProjection _ = Q ≫ SSet.const (sharedOvercategoryVertex k) :=
    pullback.condition
  have hΨ : Ψ ≫ leftJoinExtensionsProjection (SSet.yonedaEquiv.symm f.edge) =
      leftJoinExtensionsProjection _ ≫ leftJoinExtensionsProjection _ := by
    rw [← hΨ₀, Category.assoc,
      LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_projection]
  let θ : coneFiber (SSet.const (sharedOvercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _)
      (sharedOvercategoryVertex k) ⟶ coneFiber (SSet.yonedaEquiv.symm f.edge) x :=
    pullback.lift (P ≫ Ψ) Q (by
      rw [Category.assoc, hΨ, ← Category.assoc, hPQ, Category.assoc, SSet.const_comp,
        sharedOvercategoryVertex_projection])
  have hθ : θ ≫ pullback.fst _ _ = P ≫ Ψ := pullback.lift_fst _ _ _
  have hk : (SSet.const κ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst _ _ =
      SSet.const (sharedOvercategoryVertex k) := by
    rw [SSet.const_comp, hκ]
  refine ⟨θ, ?_, ?_⟩
  · refine IsPullback.of_right (h₁₂ := pullback.fst _ _) ?_ ?_
      (isPullback_coneFiberRestrictTo _ h₀ x)
    · rw [hθ, hk]
      refine (IsPullback.of_hasPullback (leftJoinExtensionsProjection
        (SSet.const (sharedOvercategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _))
        (SSet.const (sharedOvercategoryVertex k))).of_iso (Iso.refl _) (asIso Ψ) (Iso.refl _)
        (Iso.refl _) ?_ ?_ ?_ ?_
      · simp [P]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simpa using hΨ₀.symm
      · simp
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hk, ← (isPullback_coneFiberRestrictTo _ h₀ x).w,
          ← Category.assoc, hθ, Category.assoc, hΨ₀, hPQ]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst, ← Category.assoc, hθ,
      Category.assoc, hΨ₁]

/-- The mapping space from `k` to `f` in the slice is the strict fibre over `k` of the restriction
of cones over `f` with source `x` to the target of `f`. The restriction to the source of `f` becomes
the map induced by the projection of the slice. -/
private theorem exists_isPullback_overEdge {x c d : C _⦋0⦌} (f : Edge c d) (k : Edge x d) :
    ∃ θ : Map (sharedOvercategoryVertex k) (sharedOvercategoryVertex f) ⟶
        rightMappingSpaceOverEdge x f,
      IsPullback θ (stdSimplex.isTerminalObj₀.from _) (rightMappingSpaceOverEdgeToTarget x f)
        (SSet.const ((rightMappingSpaceVertexEquiv x d).symm k)) ∧
      θ ≫ rightMappingSpaceOverEdgeToSource x f =
        rightMappingSpaceMapTo (leftJoinExtensionsProjection _) _ _
          (sharedOvercategoryVertex_projection k) (sharedOvercategoryVertex_projection f) := by
  obtain ⟨θ, h₁, h₂⟩ := exists_isPullback_coneFiber f k
    (f.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero d))
    (f.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero c)) _ (vertexEquiv_symm_fst k)
  refine ⟨θ, ?_, ?_⟩
  · rw [LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    exact h₁
  · rw [rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo]
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (h₂.trans (mapTo_comp_fst _ _ _).symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem mapTo_comp {X Y Z : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) {x y : X _⦋0⦌}
    {x' y' : Y _⦋0⦌} {x'' y'' : Z _⦋0⦌} (hx : F.app (op ⦋0⦌) x = x') (hy : F.app (op ⦋0⦌) y = y')
    (hx' : G.app (op ⦋0⦌) x' = x'') (hy' : G.app (op ⦋0⦌) y' = y'') {H : X ⟶ Z} (hH : F ≫ G = H) :
    rightMappingSpaceMapTo F x y hx hy ≫ rightMappingSpaceMapTo G x' y' hx' hy' =
      rightMappingSpaceMapTo H x y (by rw [← hH, NatTrans.comp_app, ConcreteCategory.comp_apply,
        hx, hx']) (by rw [← hH, NatTrans.comp_app, ConcreteCategory.comp_apply, hy, hy']) := by
  subst hx hy hx' hy' hH
  simp only [rightMappingSpaceMapTo, eqToHom_refl, Category.comp_id]
  exact (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp F G x y).symm

private theorem mapTo_id {X : SSet.{u}} {x y : X _⦋0⦌} {F : X ⟶ X} (hF : F = 𝟙 X)
    (hx : F.app (op ⦋0⦌) x = x) (hy : F.app (op ⦋0⦌) y = y) :
    rightMappingSpaceMapTo F x y hx hy = 𝟙 _ := by
  subst hF
  rw [rightMappingSpaceMapTo, eqToHom_refl, Category.comp_id]
  exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_id x y

private theorem isIso_mapTo {X Y : SSet.{u}} (e : X ≅ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (hx : e.hom.app (op ⦋0⦌) x = x') (hy : e.hom.app (op ⦋0⦌) y = y') :
    IsIso (rightMappingSpaceMapTo e.hom x y hx hy) := by
  have h (z : X _⦋0⦌) : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) z) = z :=
    ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) z
  have hx' : e.inv.app (op ⦋0⦌) x' = x := by rw [← hx, h]
  have hy' : e.inv.app (op ⦋0⦌) y' = y := by rw [← hy, h]
  refine ⟨rightMappingSpaceMapTo e.inv x' y' hx' hy', ?_, ?_⟩
  · rw [mapTo_comp _ _ _ _ _ _ e.hom_inv_id, mapTo_id rfl]
  · rw [mapTo_comp _ _ _ _ _ _ e.inv_hom_id, mapTo_id rfl]

/-- The map of mapping spaces `Map_{C/d}(v, f) ⟶ Map_C(x, c)` given by the projection of the slice,
for `f : c ⟶ d` and an object `v` of the slice with source `x`. -/
@[expose] def sliceMappingSpaceProjection {x c d : C _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) (f : Edge c d)
    (hx : (simplicialOvercategoryProjection _).app (op ⦋0⦌) v = x) :
    Map v (overcategoryVertex f) ⟶ Map x c :=
  rightMappingSpaceMapTo (simplicialOvercategoryProjection _) _ _ hx
    (simplicialOvercategoryProjection_overcategoryVertex f)

/-- **Mapping spaces in a slice are homotopy fibres.** Let `f : c ⟶ d` be an arrow of an ∞-category
`C`, and let `v` be the object of `C_{/d}` given by an arrow `k : x ⟶ d`. Then `Map_{C/d}(v, f)` is
the homotopy fibre over `k` of the map `Map_C(x, c) ⟶ Map_C(x, d)` given by composition with `f`:
for every replacement `R` of this map by a Kan fibration there is a homotopy equivalence `φ` from
`Map_{C/d}(v, f)` to the strict fibre of `R` over `k`. In the homotopy category of spaces, the
composite of `φ` and the inclusion of the fibre is the composite of the projection
`Map_{C/d}(v, f) ⟶ Map_C(x, c)` and the equivalence `R.i`. -/
theorem exists_sliceMappingSpace_equivalence_fiber [C.Quasicategory] {x c d : C _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} {k : Edge x d}
    (hv : overcategoryVertex k = v) (f : Edge c d)
    (R : KanFibrationReplacement (edgePostcompose x f)) :
    ∃ φ : Map v (overcategoryVertex f) ⟶
        pullback R.p (SSet.const ((rightMappingSpaceVertexEquiv x d).symm k) :
          (Δ[0] : SSet.{u}) ⟶ Map x d),
      HasSimplicialHomotopyInverse φ ∧
      toKanHomotopyCategory.map φ ≫ toKanHomotopyCategory.map (pullback.fst _ _) =
        toKanHomotopyCategory.map (sliceMappingSpaceProjection v f
          (hv ▸ simplicialOvercategoryProjection_overcategoryVertex k)) ≫
          toKanHomotopyCategory.map R.i := by
  subst hv
  let K := toKanHomotopyCategory.{u}
  let v : (Δ[0] : SSet.{u}) ⟶ Map x d := SSet.const ((rightMappingSpaceVertexEquiv x d).symm k)
  have : (Map x c).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x c
  have : (Map x d).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x d
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let S := edgePostcomposeReplacement x f
  obtain ⟨θ, hθ, hθs⟩ := exists_isPullback_overEdge f k
  obtain ⟨R₀, hR₀⟩ := KanFibrationReplacement.exists_anodyne (edgePostcompose x f)
  have : R₀.obj.KanComplex := R₀.kanComplex_obj
  -- Compare the fibres of any replacement with those of `R₀`.
  have key (T : KanFibrationReplacement (edgePostcompose x f)) :
      ∃ (l : R₀.obj ⟶ T.obj) (m : pullback R₀.p v ⟶ pullback T.p v), R₀.i ≫ l = T.i ∧
        IsIso (K.map l) ∧ IsIso (K.map m) ∧ m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ l := by
    have : T.obj.KanComplex := T.kanComplex_obj
    have : (pullback R₀.p v).KanComplex := kanComplex_vertexFiber R₀.p _
    have : (pullback T.p v).KanComplex := kanComplex_vertexFiber T.p _
    have sq : CommSq T.i R₀.i T.p R₀.p := ⟨by rw [T.fac, R₀.fac]⟩
    obtain ⟨l⟩ := ((hR₀ T.p (mem_fibrations T.p)).sq_hasLift sq).exists_lift
    have hl : HasSimplicialHomotopyInverse l.l :=
      hasSimplicialHomotopyInverse_of_comp_left R₀.hasSimplicialHomotopyInverse
        (by rw [l.fac_left]; exact T.hasSimplicialHomotopyInverse)
    have hm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (p := R₀.p) (t := v) (p' := T.p) (t' := v) (𝟙 Δ[0]) l.l (𝟙 _) (by simp)
      (by simpa using l.fac_right) (hasSimplicialHomotopyInverse_of_isIso _) hl
      (hasSimplicialHomotopyInverse_of_isIso _)
    exact ⟨l.l, _, l.fac_left,
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hl,
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hm,
      pullback.lift_fst _ _ _⟩
  obtain ⟨l₁, m₁, hl₁, _, _, hm₁⟩ := key S
  obtain ⟨l, m, hl, _, _, hm⟩ := key R
  have : (pullback R₀.p v).KanComplex := kanComplex_vertexFiber R₀.p _
  have : (pullback R.p v).KanComplex := kanComplex_vertexFiber R.p _
  have : S.obj.KanComplex := S.kanComplex_obj
  have : (pullback S.p v).KanComplex := kanComplex_vertexFiber S.p _
  have hm₁h : HasSimplicialHomotopyInverse m₁ :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ‹_›
  obtain ⟨n, ⟨N₁⟩, ⟨N₂⟩⟩ := hm₁h
  have hKn : K.map n ≫ K.map m₁ = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨N₂⟩
  -- The mapping space in the slice is the strict fibre of the replacement `S`.
  let i := simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  have hv (y : C _⦋0⦌) (g : Edge y d) :
      i.hom.app (op ⦋0⦌) (overcategoryVertex g) = sharedOvercategoryVertex g :=
    ConcreteCategory.congr_hom (congr_app i.inv_hom_id (op ⦋0⦌)) _
  let α : Map (overcategoryVertex k) (overcategoryVertex f) ⟶
      Map (sharedOvercategoryVertex k) (sharedOvercategoryVertex f) :=
    rightMappingSpaceMapTo i.hom _ _ (hv _ k) (hv _ f)
  have hα : IsIso α := isIso_mapTo i _ _
  let β : Map (sharedOvercategoryVertex k) (sharedOvercategoryVertex f) ≅ pullback S.p v :=
    IsPullback.isoPullback (f := S.p) (g := v) hθ
  have hβ : β.hom ≫ pullback.fst _ _ = θ := IsPullback.isoPullback_hom_fst (f := S.p) (g := v) hθ
  have hαθ : α ≫ θ ≫ rightMappingSpaceOverEdgeToSource x f =
      sliceMappingSpaceProjection _ f (simplicialOvercategoryProjection_overcategoryVertex k) := by
    rw [hθs]
    exact mapTo_comp _ _ _ _ _ _ (simplicialOvercategoryIsoShared_projection _)
  let r : S.obj ⟶ Map x c := rightMappingSpaceOverEdgeToSource x f
  have hr : S.i ≫ r = 𝟙 _ :=
    LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection_comp x f
  have : IsIso (K.map R₀.i) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      R₀.hasSimplicialHomotopyInverse
  have hl₁r : K.map l₁ ≫ K.map r ≫ K.map R₀.i = 𝟙 _ := by
    rw [← cancel_epi (K.map R₀.i), ← Category.assoc, ← Functor.map_comp, hl₁, ← Category.assoc,
      ← Functor.map_comp, hr, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have hKm₁ := congrArg K.map hm₁
  have hKm := congrArg K.map hm
  rw [Functor.map_comp, Functor.map_comp] at hKm₁ hKm
  have hn : K.map n ≫ K.map (pullback.fst R₀.p v) =
      K.map (pullback.fst S.p v) ≫ K.map r ≫ K.map R₀.i := by
    calc K.map n ≫ K.map (pullback.fst R₀.p v)
        = K.map n ≫ (K.map (pullback.fst R₀.p v) ≫ K.map l₁) ≫ K.map r ≫ K.map R₀.i := by
          rw [Category.assoc, hl₁r, Category.comp_id]
      _ = _ := by rw [← hKm₁, Category.assoc, ← Category.assoc (K.map n), hKn, Category.id_comp]
  have : IsIso (K.map n) := by
    have : IsIso (K.map n ≫ K.map m₁) := by rw [hKn]; infer_instance
    exact IsIso.of_isIso_comp_right (K.map n) (K.map m₁)
  have hM : (Map (overcategoryVertex k) (overcategoryVertex f)).KanComplex := by
    have : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    exact LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  refine ⟨α ≫ β.hom ≫ n ≫ m, ?_, ?_⟩
  · rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan]
    simp only [Functor.map_comp]
    infer_instance
  · calc K.map (α ≫ β.hom ≫ n ≫ m) ≫ K.map (pullback.fst _ _)
        = K.map α ≫ K.map β.hom ≫ (K.map n ≫ K.map (pullback.fst R₀.p v)) ≫ K.map l := by
          simp only [Functor.map_comp, Category.assoc, hKm]
      _ = (K.map α ≫ (K.map β.hom ≫ K.map (pullback.fst S.p v)) ≫ K.map r) ≫
            K.map R₀.i ≫ K.map l := by
          rw [hn]
          simp only [Category.assoc]
      _ = _ := by
          rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hβ,
            hl]
          exact congrArg (K.map · ≫ K.map R.i) hαθ

end

end HigherToposTheory
