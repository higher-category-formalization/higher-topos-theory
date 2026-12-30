module

public import HigherToposTheory.Chapter5.SpacesCotensorPoints
public import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
public import HigherToposTheory.Chapter7.SkyscraperSheaves

import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter7.SheafLimits
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
# Connective sheaves of spaces have local boundary fillers

Let `F` be a sheaf of spaces on a topological space `X`, that is, an object of the
infinity-category `Shv(X)` of
[HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781). If the map from
`F` to the final sheaf is `n`-connective
([HTT Definition 6.5.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679)), then for
`k ≤ n` every map `∂Δ[k] ⟶ F(V)` extends to `Δ[k]` locally on `V`. This is the form in which the
proof of [HTT Theorem 7.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757) uses the
connectivity of `F`. The case `k = 0` is
`IsEffectiveEpimorphism.exists_nonempty_sheafSections_of_isFinal`.

## Proof

Let `k = j + 1`, let `x` be a point of `V`, and let `ev : a ⟶ F` be the evaluation at the last
vertex of the cotensor `a` of `F` by `∂Δ[j + 1]`. The components of `a(V)` are the homotopy classes
of maps from `∂Δ[j + 1]` to `F(V)`. Let `T` be the skyscraper sheaf at `x` whose values are
propositions. There is a morphism `φ : a ⟶ T` which sends a class over `V` to the proposition that
it becomes the class of a constant map on some open neighborhood of `x` in `V`. Since `T` is
`0`-truncated and the homotopy group of `F` in degree `j` is trivial, `φ` factors through `ev` in
the homotopy category. So `φ` has the same value on the class of `g` as on the class of the
constant map at the last vertex of `g`, and this value is true. Hence `g` is homotopic to a constant
map near `x`, and it extends to the simplex there.

The argument does not use sheafification.

## Main results

- `IsNConnective.exists_local_boundary_filler`: local fillers near a point, for any sheaf with an
  `n`-connective map to a final object of `Shv(X)`, and any `k ≤ n`.
- `IsNConnective.exists_cover_boundary_extension`: the same with an open cover.
- `HasTrivialHomotopyGroup.exists_local_boundary_filler`: in one degree, from the vanishing of one
  homotopy group.
- `simplicialLeftConeLeg_boundaryLastVertex`: the evaluation `sphereEvaluation` at the last vertex
  as a leg of the cone, in the form used by `mapπ₀_eval_conePointClass`.
- `isCartesianFibration_arrowTarget_sheavesOfSpace_spaces`: `Shv(X)` has pullbacks.
- `mapπ₀_sheafSectionsMap_comp`, `mapπ₀_sheafSectionsRestriction_comp`: the maps on path components
  of sections are functorial.
- `simplicialMapClasses_map_sheafSectionsRestriction_comp`: for a sheaf of spaces `F`, the maps
  induced by restriction on homotopy classes of maps `∂Δ[j + 1] ⟶ F(V)` compose as restrictions
  do. The restriction maps of `F` themselves compose only up to homotopy.

The space `X` is in `Type (u + 1)`, as for the other results on `Shv(X)` with coefficients
`spaces.{u}`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- The leg of a cone over the sphere at its last vertex is the edge used in the definition of the
homotopy groups. So `mapπ₀_eval_conePointClass` applies to the evaluation at the base point. -/
theorem simplicialLeftConeLeg_boundaryLastVertex (n : ℕ) :
    simplicialLeftConeLeg.{u} (boundaryLastVertex n) = sphereEvaluationEdge n := by
  rfl

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The target projection of the arrows of `Shv(X)` is a Cartesian fibration. In other words,
`Shv(X)` has pullbacks. -/
theorem isCartesianFibration_arrowTarget_sheavesOfSpace_spaces :
    IsCartesianFibration (arrowEndpoint (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro p
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := by
    intro d
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Λ[2, 2] : SSet.{u + 1}).obj d)
    exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)
  obtain ⟨q, hq, hlim, _⟩ := exists_limitDiagram_sheavesOfSpace_spaces p
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 ?_⟩
  simpa only [c, Equiv.apply_symm_apply] using hlim

/-! ### Path components of sections -/

section Components

variable {F G H : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}

/-- The maps on path components induced by morphisms of sheaves are compatible with composition. -/
theorem mapπ₀_sheafSectionsMap_comp {f : Edge F G} {g : Edge G H} {h : Edge F H}
    (e : homMk f ≫ homMk g = homMk h) (V : Opens X) (c : π₀ (sheafSections F V)) :
    mapπ₀ (sheafSectionsMap g V) (mapπ₀ (sheafSectionsMap f V) c) =
      mapπ₀ (sheafSectionsMap h V) c := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq e
  let t' := t.map ((sheavesOfSpace X spaces.{u}).ι ≫ evalAtVertex (posetOpVertex V) spaces.{u})
  let s : Edge.CompStruct (sheafValueMap f V) (sheafValueMap g V) (sheafValueMap h V) :=
    Edge.CompStruct.mk t'.simplex t'.d₂ t'.d₀ t'.d₁
  exact (mapπ₀_comp_apply _ _ c).symm.trans (congrFun (mapπ₀_spacesHom_comp s) c)

/-- The maps on path components induced by restrictions are compatible with composition. -/
theorem mapπ₀_sheafSectionsRestriction_comp {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U)
    (c : π₀ (sheafSections F U)) :
    mapπ₀ (sheafSectionsRestriction F hWV) (mapπ₀ (sheafSectionsRestriction F hVU) c) =
      mapπ₀ (sheafSectionsRestriction F (hWV.trans hVU)) c := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (homOfLE hVU).op (homOfLE hWV).op
    (homOfLE (hWV.trans hVU)).op).2 rfl
  exact (mapπ₀_comp_apply _ _ c).symm.trans
    (congrFun (mapπ₀_spacesHom_comp (t.map (sheafDiagram F))) c)

end Components

/-! ### Local fillers -/

section Fillers

variable {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}

private instance (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (V : Opens X) :
    (sheafSections F V).KanComplex :=
  (spaces.vertexEquiv (sheafValue F V)).property

/-! Homotopy classes of spheres in `F(V)` as components of the sections of the cotensor `a`. -/

section Classes

variable {j : ℕ} {a : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
  (q : simplicialLeftCone (∂Δ[j + 1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
  (ha : simplicialLeftConePoint.app _ ≫ q = SSet.const a)
  (hF : simplicialLeftConeDiagram.app _ ≫ q = SSet.const F)

private theorem comp_ι_eq_const {T L : SSet.{u + 1}} {i : T ⟶ L}
    {q : L ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (h : i ≫ q = SSet.const F) : i ≫ q ≫ (sheavesOfSpace X spaces.{u}).ι =
      SSet.const (functionSpaceVertexEquiv _ _ (sheafDiagram F)) := by
  rw [← Category.assoc, h, SSet.const_comp]
  exact congrArg SSet.const (Equiv.apply_symm_apply _ _).symm

/-- The homotopy class of maps from the sphere to `F(V)` given by a component of `a(V)`. -/
private def sphereClass (V : Opens X) (c : π₀ (sheafSections a V)) :
    (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj (sheafSections F V) :=
  conePointClass (boundaryULiftIso.{u} (j + 1))
    ((q ≫ (sheavesOfSpace X spaces.{u}).ι) ≫ evalAtVertex (posetOpVertex V) _)
    (comp_evalAtVertex_eq_const (comp_ι_eq_const ha) (posetOpVertex V))
    (comp_evalAtVertex_eq_const (comp_ι_eq_const hF) (posetOpVertex V)) c

private theorem sphereClass_restriction {W V : Opens X} (h : W ≤ V) (c : π₀ (sheafSections a V)) :
    sphereClass q ha hF W (mapπ₀ (sheafSectionsRestriction a h) c) =
      (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (sheafSectionsRestriction F h)
        (sphereClass q ha hF V c) :=
  conePointClass_evalAtVertex_naturality (boundaryULiftIso.{u} (j + 1)) _ (comp_ι_eq_const ha)
    (comp_ι_eq_const hF) (nerve.edgeMk (homOfLE h).op) c

private theorem sphereClass_surjective (hq : IsLimitDiagram q) (V : Opens X) :
    Function.Surjective (sphereClass q ha hF V) := by
  let : FunctorToTypes.Small.{u} (∂Δ[j + 1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  exact (conePointClass_bijective _ _ (comp_evalAtVertex_eq_const (comp_ι_eq_const ha) _)
    (comp_evalAtVertex_eq_const (comp_ι_eq_const hF) _)
    ((isLimitDiagram_sheavesOfSpace_spaces_iff q).1 hq V)).2

private theorem eval_sphereClass {ev : Edge a F}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge j ≫ q) (V : Opens X)
    (c : π₀ (sheafSections a V)) :
    mapπ₀ (evalAtVertex (boundaryLastVertex j) _) (sphereClass q ha hF V c) =
      mapπ₀ (sheafSectionsMap ev V) c := by
  refine mapπ₀_eval_conePointClass (boundaryULiftIso.{u} (j + 1)) _ _ _ (boundaryLastVertex j)
    (sheafValueMap ev V) ?_ c
  rw [boundaryULiftIso_hom_boundaryLastVertex, simplicialLeftConeLeg_boundaryLastVertex]
  have h : SSet.yonedaEquiv.symm (sheafValueMap ev V).edge = SSet.yonedaEquiv.symm ev.edge ≫
      (sheavesOfSpace X spaces.{u}).ι ≫ evalAtVertex (posetOpVertex V) spaces.{u} := by
    rw [SSet.yonedaEquiv_symm_comp]
    rfl
  rw [h, hev]
  exact Category.assoc _ _ _

end Classes

/-- **Restriction of sphere classes is functorial.** For a sheaf of spaces `F`, restricting a
homotopy class of maps `∂Δ[j + 1] ⟶ F(U)` first to `V` and then to `W` gives its restriction to
`W`. The classes are the path components of the sections of the cotensor of `F` by the sphere, on
which the restriction maps compose. -/
theorem simplicialMapClasses_map_sheafSectionsRestriction_comp
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (j : ℕ) {U V W : Opens X}
    (hWV : W ≤ V) (hVU : V ≤ U)
    (γ : (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj (sheafSections F U)) :
    (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (sheafSectionsRestriction F hWV)
        ((simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (sheafSectionsRestriction F hVU) γ) =
      (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map
        (sheafSectionsRestriction F (hWV.trans hVU)) γ := by
  let : FunctorToTypes.Small.{u} (∂Δ[j + 1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  obtain ⟨q, hF, hlim, -⟩ := exists_limitDiagram_sheavesOfSpace_spaces
    (SSet.const F : (∂Δ[j + 1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
  let a := SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)
  have ha : simplicialLeftConePoint.app _ ≫ q = SSet.const a := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const a).symm
  obtain ⟨c, rfl⟩ := sphereClass_surjective q ha hF hlim U γ
  rw [← sphereClass_restriction, ← sphereClass_restriction, ← sphereClass_restriction,
    mapπ₀_sheafSectionsRestriction_comp]

/-- **Local fillers from a trivial homotopy group.** Let `F` be a sheaf of spaces on `X` whose
homotopy group in degree `j` is trivial, and let `g` be a map from `∂Δ[j + 1]` to the Kan complex
`F(V)`. Then every point `x` of `V` has an open neighborhood `W ⊆ V` such that the restriction of
`g` to `W` extends to `Δ[j + 1]`. -/
theorem HasTrivialHomotopyGroup.exists_local_boundary_filler {j : ℕ}
    (h : HasTrivialHomotopyGroup F j) {V : Opens X} (g : (∂Δ[j + 1] : SSet.{u}) ⟶ sheafSections F V)
    {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ h : (Δ[j + 1] : SSet.{u}) ⟶ sheafSections F W,
      (SSet.boundary (j + 1)).ι ≫ h = g ≫ sheafSectionsRestriction F hWV := by
  obtain ⟨q, hF, hlim, -⟩ := id h
  let a := SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)
  let ev : Edge a F := sphereEvaluation q hF
  have hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge j ≫ q :=
    yonedaEquiv_symm_sphereEvaluation_edge q hF
  have ha : simplicialLeftConePoint.app _ ≫ q = SSet.const a := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const a).symm
  let cl := sphereClass q ha hF
  let P (V : Opens X) (c : π₀ (sheafSections a V)) : Prop :=
    ∃ (W : Opens X) (hWV : W ≤ V) (y : (sheafSections F W) _⦋0⦌), x ∈ W ∧
      (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (sheafSectionsRestriction F hWV) (cl V c) =
        simplicialMapClass (SSet.const y)
  have map_const {V W : Opens X} (h : W ≤ V) (y : (sheafSections F V) _⦋0⦌) :
      (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (sheafSectionsRestriction F h)
        (simplicialMapClass (SSet.const y)) =
          simplicialMapClass (SSet.const ((sheafSectionsRestriction F h).app (op ⦋0⦌) y)) := by
    rw [simplicialMapClasses_map_class, SSet.const_comp]
  obtain ⟨φ, hφ⟩ := exists_edge_skyscraperSheaf a x (ULift.{u} Prop) (fun V _ c ↦ ⟨P V c⟩) (by
    intro V U hVU hx c
    refine congrArg ULift.up (propext ⟨?_, ?_⟩)
    · rintro ⟨W, hWV, y, hxW, hy⟩
      refine ⟨W, hWV.trans hVU, y, hxW, ?_⟩
      rw [← simplicialMapClasses_map_sheafSectionsRestriction_comp j hWV hVU, ← hy]
      exact congrArg _ (sphereClass_restriction q ha hF hVU c).symm
    · rintro ⟨W, hWU, y, hxW, hy⟩
      refine ⟨W ⊓ V, inf_le_right, _, ⟨hxW, hx⟩, Eq.trans ?_ (map_const inf_le_left y)⟩
      rw [← hy, simplicialMapClasses_map_sheafSectionsRestriction_comp j inf_le_left hWU]
      exact (congrArg _ (sphereClass_restriction q ha hF hVU c)).trans
        (simplicialMapClasses_map_sheafSectionsRestriction_comp j _ _ _))
  obtain ⟨χ, hχ⟩ := h.exists_sphereEvaluation_comp_eq
    isCartesianFibration_arrowTarget_sheavesOfSpace_spaces isFinal_openSubterminal_top hF hlim hev
    (isTruncatedObject_skyscraperSheaf x (ULift.{u} Prop)) (homMk φ)
  obtain ⟨χ, rfl⟩ : ∃ χ' : Edge F (skyscraperSheaf x (ULift.{u} Prop)), homMk χ' = χ :=
    exists_edge_of_homotopyCategory_hom χ
  let y : (sheafSections F V) _⦋0⦌ := g.app (op ⦋0⦌) (boundaryLastVertex j)
  obtain ⟨c, hc⟩ := sphereClass_surjective q ha hF hlim V (simplicialMapClass g)
  obtain ⟨c', hc'⟩ := sphereClass_surjective q ha hF hlim V (simplicialMapClass (SSet.const y))
  have hcc : mapπ₀ (sheafSectionsMap ev V) c = mapπ₀ (sheafSectionsMap ev V) c' := by
    rw [← eval_sphereClass q ha hF hev, ← eval_sphereClass q ha hF hev, hc, hc',
      mapπ₀_eval_simplicialMapClass, mapπ₀_eval_simplicialMapClass]
    exact congrArg π₀.mk (const_app_vertex _ _).symm
  have hP : P V c = P V c' := by
    apply ULift.up_injective
    rw [← hφ V hx c, ← hφ V hx c', ← mapπ₀_sheafSectionsMap_comp hχ,
      ← mapπ₀_sheafSectionsMap_comp hχ, hcc]
  obtain ⟨W, hWV, z, hxW, hz⟩ : P V c := by
    rw [hP]
    exact ⟨V, le_rfl, _, hx, (congrArg _ hc').trans (map_const le_rfl y)⟩
  refine ⟨W, hWV, hxW, (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2 ⟨z, ?_⟩⟩
  rw [← hz, ← simplicialMapClasses_map_class, ← hc]

/-- **Local fillers from connectivity.** Let `F` be a sheaf of spaces on `X` whose map to a final
object of `Shv(X)` is `n`-connective, and let `g` be a map from `∂Δ[k]` to `F(V)` with `k ≤ n`. Then
every point `x` of `V` has an open neighborhood `W ⊆ V` such that the restriction of `g` to `W`
extends to `Δ[k]`. For `n = ∞` there is no condition on `k`. -/
theorem IsNConnective.exists_local_boundary_filler
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) {f : Edge F t}
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) {k : ℕ}
    (hk : ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n) {V : Opens X}
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections F V) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections F W,
      (SSet.boundary k).ι ≫ h = g ≫ sheafSectionsRestriction F hWV := by
  cases k with
  | zero =>
    have hf₀ : IsEffectiveEpimorphism f := by
      cases n with
      | bot => exact absurd hk (by simp)
      | coe n => exact hf.1
    obtain ⟨W, hxW, hWV, ⟨s⟩⟩ := hf₀.exists_nonempty_sheafSections_of_isFinal ht hx
    exact ⟨W, hWV, hxW, SSet.yonedaEquiv.symm s, by ext⟩
  | succ j =>
    refine HasTrivialHomotopyGroup.exists_local_boundary_filler
      (hf.hasTrivialHomotopyGroup_source ht (lt_of_lt_of_le ?_ hk)) g hx
    exact_mod_cast j.lt_succ_self

/-- **Local fillers from connectivity, for covers.** If the map from `F` to a final object of
`Shv(X)` is `n`-connective and `k ≤ n`, then for every map `g` from `∂Δ[k]` to `F(V)` there is an
open cover of `V` such that the restriction of `g` to each member extends to `Δ[k]`. -/
theorem IsNConnective.exists_cover_boundary_extension
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) {f : Edge F t}
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) {k : ℕ}
    (hk : ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n) (V : Opens X)
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections F V) :
    ∃ (ι : Type (u + 1)) (W : ι → Opens X) (hW : ∀ i, W i ≤ V), (V : Set X) ⊆ ⋃ i, (W i : Set X) ∧
      ∀ i, ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections F (W i),
        (SSet.boundary k).ι ≫ h = g ≫ sheafSectionsRestriction F (hW i) := by
  choose W hWV hxW h hh using fun x : V ↦ hf.exists_local_boundary_filler ht hk g x.2
  exact ⟨V, W, hWV, fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩, fun x ↦ ⟨h x, hh x⟩⟩

end Fillers

end

end HigherToposTheory
