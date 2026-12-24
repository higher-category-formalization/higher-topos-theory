module

public import HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim
public import HigherToposTheory.Chapter7.LocalBoundaryFillers

import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
# Connective strict sheaves on spaces of finite covering dimension have global sections

Let `F` be a presheaf of Kan complexes on a space `X` which is a sheaf for the open covers. It gives
an object of the infinity-category `Shv(X)` of sheaves of spaces, formed on the universe lift of
`X` (`isSimplicialPresheafSheaf_iff_mem_sheavesOfSpace`). Suppose that the map from this object to
the final sheaf is `n`-connective
([HTT Definition 6.5.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679)).

## Main results

- `IsNConnective.isLocallyConnective`: `F` is locally `n`-connective in the sense of
  `IsLocallyConnective`. That is, maps `∂Δ[k] ⟶ F(U)` with `k ≤ n` extend to `Δ[k]` on the members
  of an open cover of `U`.
- `IsNConnective.nonempty_obj_top_of_hasCoveringDimLE`: if `X` is paracompact and normal, of
  covering dimension at most `n`, then `F(X)` has a vertex.
- `IsNConnective.nonempty_edge_of_hasCoveringDimLE`: under the same hypotheses there is a morphism
  from the final sheaf to `F`. For this `F` it is the condition in the definition of homotopy
  dimension at most `n`
  ([HTT Definition 7.2.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=735)).
- `nonempty_edge_iff_nonempty_sheafSections_top`: for every sheaf of spaces, morphisms from a final
  sheaf exist exactly when there is a global section.

## The rest of HTT Theorem 7.2.3.6

[HTT Theorem 7.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757) states the last
conclusion for every `n`-connective object of `Shv(X)`. This is the theorem
`hasHomotopyDimensionLE_sheavesOfSpace` of the module
`HigherToposTheory.Chapter7.HomotopyDimensionParacompact`.
It follows from the case of strict sheaves treated here, because every object of `Shv(X)` is
equivalent to the object given by some strict sheaf `F` (`exists_strictSheaf_iso`).
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Global sections as morphisms from the final sheaf -/

section GlobalSections

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- A diagram on the open subsets receives a morphism from the constant diagram at its value on the
whole space, given by the restriction maps. -/
private theorem nonempty_edge_const_top (g : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}) :
    Nonempty (Edge (functionSpaceVertexEquiv _ _
      (SSet.const (g.app (op ⦋0⦌) (posetOpVertex ⊤)) : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}))
        (functionSpaceVertexEquiv _ _ g)) := by
  let K : (Opens X)ᵒᵖ ⥤ (Opens X)ᵒᵖ := (Functor.const _).obj (op ⊤)
  let α : K ⟶ 𝟭 _ :=
    { app V := (homOfLE le_top).op
      naturality _ _ _ := Subsingleton.elim _ _ }
  refine nonempty_edge_functionSpace_of_cylinder (nerveNatTransCylinder α ≫ g) ?_ ?_
  · rw [← Category.assoc, ι₀_nerveNatTransCylinder, ← SSet.const_comp]
    refine congrArg (· ≫ g) ?_
    refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
    exact CategoryTheory.Functor.ext (F := (c : ComposableArrows (Opens X)ᵒᵖ n.len) ⋙ K)
      (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  · rw [← Category.assoc, ι₁_nerveNatTransCylinder]
    exact Category.id_comp g

/-- A morphism gives a morphism of constant diagrams. -/
private theorem nonempty_edge_const {K C : SSet.{u + 1}} {y z : C _⦋0⦌} (e : Edge y z) :
    Nonempty (Edge (functionSpaceVertexEquiv K C (SSet.const y))
      (functionSpaceVertexEquiv K C (SSet.const z))) := by
  refine nonempty_edge_functionSpace_of_cylinder
    (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) ?_ ?_
  · rw [SSet.ι₀_snd_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _),
      ← SSet.stdSimplex.δ_one_eq_const, Category.assoc, e.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · rw [SSet.ι₁_snd_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _),
      ← SSet.stdSimplex.δ_zero_eq_const, Category.assoc, e.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- **Global sections are morphisms from the final sheaf.** Let `t` be a final object of `Shv(X)`.
A sheaf of spaces `F` receives a morphism from `t` exactly when the Kan complex `F(X)` has a
vertex. -/
theorem nonempty_edge_iff_nonempty_sheafSections_top
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (Edge t F) ↔ Nonempty ((sheafSections F ⊤) _⦋0⦌) := by
  refine ⟨fun ⟨e⟩ ↦ nonempty_sheafSections_of_edge e ⊤ (nonempty_sheafSections_of_isFinal ht ⊤),
    fun h ↦ ?_⟩
  obtain ⟨p⟩ := (nonempty_sheafSections_iff F ⊤).1 h
  let c : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    sheafOfDiagram (SSet.const (spaces.ofKan onePointSpace.{u}))
      (isSheaf_const_of_isFinal isFinal_onePointSpace)
  obtain ⟨e₁⟩ := nonempty_edge_const (K := nerve (Opens X)ᵒᵖ) p
  obtain ⟨e₂⟩ := nonempty_edge_const_top (sheafDiagram F)
  have hc : IsFinal _ c := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ c).2 fun U ↦ by
    have h : (functionSpaceVertexEquiv _ _).symm c.val = SSet.const (spaces.ofKan onePointSpace) :=
      Equiv.symm_apply_apply _ _
    rw [sheafEvaluation_app_vertex, h, const_app_vertex]
    exact isFinal_onePointSpace
  obtain ⟨e₀, h₁, h₀⟩ := hc.exists_hom t
  obtain ⟨e⟩ : Nonempty (Edge c F) := nonempty_edge_fullSubcategory
    ⟨(e₁.comp e₂).ofEq rfl (Equiv.apply_symm_apply _ _)⟩
  exact ⟨(Edge.mk e₀ h₁ h₀).comp e⟩

end GlobalSections

/-! ### Local connectivity of strict sheaves -/

section Strict

/-- Extension problems for the map underlying an edge of `spaces` whose ends are identified with `A`
and `B` by equations. The transported map `g'` does not depend on the edge. -/
private theorem exists_extension_of_edge {K L : SSet.{u}} (i : K ⟶ L) {x : spaces.{u} _⦋0⦌}
    {A : KanCat.{u}} (hx : x = spaces.ofKan A) (g : K ⟶ A.obj) :
    ∃ g' : K ⟶ (spaces.vertexEquiv x).obj, ∀ {y : spaces.{u} _⦋0⦌} {B : KanCat.{u}}
      (_ : y = spaces.ofKan B) (e : Edge x y) (f : A ⟶ B) (_ : e.edge = (spacesEdgeOfHom f).edge),
        (∃ h, i ≫ h = g' ≫ (spacesHom e).hom) → ∃ h, i ≫ h = g ≫ f.hom := by
  subst hx
  refine ⟨g, ?_⟩
  rintro y B rfl e f he ⟨h, hh⟩
  obtain rfl := Edge.ext he
  rw [spacesHom_spacesEdgeOfHom] at hh
  exact ⟨h, hh⟩

variable {X : Type u} [TopologicalSpace X] {F : (Opens X)ᵒᵖ ⥤ SSet.{u}}
  {hF : ∀ V, (F.obj V).KanComplex} {hs : IsSheaf (strictPresheafDiagramOfSpace F hF)}

/-- The restriction maps of the sheaf given by `F` are the edges of the restriction maps of `F`. -/
private theorem sheafRestriction_strict_edge {V U : Opens (ULift.{u + 1} X)} (h : V ≤ U) :
    (sheafRestriction (sheafOfDiagram _ hs) h).edge = (spacesEdgeOfHom ((strictKanDiagram F hF).map
      (homOfLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.monotone h)).op)).edge := by
  change (sheafDiagram (sheafOfDiagram _ hs)).app (op ⦋1⦌) _ = _
  rw [sheafDiagram_sheafOfDiagram]
  refine (strictPresheafDiagram_edge _ F hF h).trans ?_
  exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl rfl)

/-- **Local fillers of a strict sheaf.** Let the sheaf be given by a presheaf `F` of Kan complexes.
Suppose that maps from the boundary of the `k`-simplex to the sections of the sheaf over `U` extend
to the simplex near `x`. Then maps from the boundary to the simplicial set `F(U)` extend near `x` as
well. -/
theorem exists_boundary_filler_of_sheafSections {k : ℕ} {U : Opens (ULift.{u + 1} X)} {x : X}
    (h : ∀ g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections (sheafOfDiagram _ hs) U,
      ∃ (W : Opens (ULift.{u + 1} X)) (hWU : W ≤ U), ULift.up x ∈ W ∧
        ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections (sheafOfDiagram _ hs) W,
          (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction _ hWU)
    (g : (∂Δ[k] : SSet.{u}) ⟶
      F.obj (op ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U))) :
    ∃ (W : Opens X) (hWU : W ≤ (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U), x ∈ W ∧
      ∃ φ : (Δ[k] : SSet.{u}) ⟶ F.obj (op W),
        (SSet.boundary k).ι ≫ φ = g ≫ F.map (homOfLE hWU).op := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨g', hg'⟩ := exists_extension_of_edge (SSet.boundary k).ι
    (x := sheafValue (sheafOfDiagram _ hs) U) (A := (strictKanDiagram F hF).obj (op (φ U)))
    (by rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ F hF U) g
  obtain ⟨W, hWU, hxW, e⟩ := h g'
  exact ⟨φ W, φ.monotone hWU, hxW, hg'
    (by rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ F hF W)
    _ _ (sheafRestriction_strict_edge hWU) e⟩

/-- **Connectivity gives local connectivity.** Let `F` be a presheaf of Kan complexes on `X` whose
diagram is a sheaf. If the map from `F` to a final object of `Shv(X)` is `n`-connective, then for
every open subset `U`, every `k ≤ n` and every map `g : ∂Δ[k] ⟶ F(U)` there is an open cover of `U`
such that the restriction of `g` to each member extends to `Δ[k]`. -/
theorem IsNConnective.isLocallyConnective
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge (sheafOfDiagram _ hs) t} {n : ℕ}
    (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    IsLocallyConnective id F n := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  intro U k hk g
  have key (x : U) : ∃ (W : Opens X) (hWU : W ≤ U), x.1 ∈ W ∧
      ∃ h : (Δ[k] : SSet.{u}) ⟶ F.obj (op W),
        (SSet.boundary k).ι ≫ h = g ≫ F.map (homOfLE hWU).op := by
    obtain ⟨U, rfl⟩ := φ.surjective U
    exact exists_boundary_filler_of_sheafSections
      (fun g' ↦ hf.exists_local_boundary_filler ht (by exact_mod_cast hk) g' x.2) g
  choose W hWU hxW h hh using key
  exact ⟨U, W, hWU, fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩, fun x ↦ ⟨h x, hh x⟩⟩

/-- **Global sections of connective strict sheaves.** Let `X` be a paracompact normal space, for
example a paracompact Hausdorff space, of covering dimension at most `n`. Let `F` be a presheaf of
Kan complexes on `X` whose diagram is a sheaf and whose map to a final object of `Shv(X)` is
`n`-connective. Then `F(X)` has a vertex. -/
theorem IsNConnective.nonempty_obj_top_of_hasCoveringDimLE [NormalSpace X] [ParacompactSpace X]
    {n : ℕ} (hX : HasCoveringDimLE X n)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge (sheafOfDiagram _ hs) t}
    (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    Nonempty ((F.obj (op ⊤)) _⦋0⦌) :=
  homotopyDim_le_of_hasCoveringDimLE_opens hX F (fun _ ↦ hF _)
    ((isSimplicialPresheafSheaf_iff_isSheaf _ F hF).2 hs) (hf.isLocallyConnective ht)

/-- **Toward HTT Theorem 7.2.3.6: strict sheaves.** Let `X` be a paracompact normal space, for
example a paracompact Hausdorff space, of covering dimension at most `n`. Let `F` be a presheaf of
Kan complexes on `X` whose diagram is a sheaf. If the map from `F` to a final object `t` of `Shv(X)`
is `n`-connective, then there is a morphism from `t` to `F`. -/
theorem IsNConnective.nonempty_edge_of_hasCoveringDimLE [NormalSpace X] [ParacompactSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge (sheafOfDiagram _ hs) t}
    (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    Nonempty (Edge t (sheafOfDiagram _ hs)) := by
  rw [nonempty_edge_iff_nonempty_sheafSections_top ht, sheafSections_strictPresheafDiagramOfSpace]
  have h := hf.nonempty_obj_top_of_hasCoveringDimLE hX ht
  rwa [map_top]

end Strict

end

end HigherToposTheory
