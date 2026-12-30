module

public import HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.SkyscraperSheaves

import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter7.FibreLocalFillers
import HigherToposTheory.Chapter7.SheafSectionsMapClasses
import HigherToposTheory.Chapter7.StrictSheafExtensions
import HigherToposTheory.Chapter7.StrictSheafPresentations
import all HigherToposTheory.Chapter7.CoveringNervePresheaf
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import all HigherToposTheory.Chapter7.StrictSheafGlobalSections

/-!
# Lifting sections along `n`-connective morphisms of sheaves

Let `f : F ⟶ G` be an `n`-connective morphism of sheaves of spaces on `X` and `U` an open subset. We
show that `F(U) ⟶ G(U)` is surjective on path components in two cases:

- `U` is paracompact and normal and has covering dimension at most `n`;
- `n = 0` and `U` is the smallest open neighbourhood of a point.

Let `s` be a section of `G` over `U`. The fibre `E` of `f` over `s` is a sheaf such that maps
`∂Δ[k] ⟶ E(V)` extend to the simplex near each point of `V`, for `k ≤ n` and `V ⊆ U`
(`IsNConnective.exists_sheafFibre`). We need a point of `E(U)`. In the second case it is the
extension for `k = 0` near the given point. In the first case we use the proof of
[HTT Theorem 7.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757) for the restriction
of `E` to `U`. Nothing is assumed for the other open subsets of `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
  TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

section Strict

variable {X : Type u} [TopologicalSpace X] {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}

/-- A map from a covering nerve on the open subsets of `U` to the restriction of `G`, regarded as a
map from the product of the covering nerve on the open subsets of `X` with a point to `G`. -/
private def tensorOfRestriction {U : Opens X} {I : Type u} [LinearOrder I] {W : I → Set.Iic U}
    (η : coveringNervePresheaf W ⟶ (Subtype.mono_coe (· ∈ Set.Iic U)).functor.op ⋙ G) :
    presheafTensor (coveringNervePresheaf fun j ↦ (W j).1) (Δ[0] : SSet.{u}) ⟶ G :=
  have le {V : (Opens X)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
      (p : ((coveringNervePresheaf fun j ↦ (W j).1).obj V).obj m) : V.unop ≤ U :=
    (orderedSimplexEquiv m.unop p 0).2.trans (W _).2
  { app V :=
      { app m := TypeCat.ofHom fun x ↦ (η.app (op ⟨V.unop, le x.1⟩)).app m x.1
        naturality m m' f := by
          ext x
          exact ConcreteCategory.congr_hom ((η.app (op ⟨V.unop, le x.1⟩)).naturality f) x.1 }
    naturality V V' f := by
      ext m x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality
        (homOfLE (leOfHom f.unop) : (⟨V'.unop, (leOfHom f.unop).trans (le x.1)⟩ : Set.Iic U) ⟶
          ⟨V.unop, le x.1⟩).op) m) x.1 }

/-- **Sections over an open subset of covering dimension at most `n`.** Let `G` be a strict
simplicial sheaf of Kan complexes on `X`. Let `U` be an open subset of `X` which is paracompact and
normal and has covering dimension at most `n`. Suppose that for `k ≤ n` maps from the boundary of
the `k`-simplex to the sections of `G` over open subsets of `U` extend locally to the simplex. Then
`G(U)` is not empty. -/
theorem nonempty_obj_of_local_boundary_fillers_le (hG : ∀ V, (G.obj V).KanComplex)
    (hs : IsSimplicialPresheafSheaf (openCoverCoverage id) G) {U : Opens X} [NormalSpace U]
    [ParacompactSpace U] {n : ℕ} (hU : HasCoveringDimLE U n)
    (hloc : ∀ k ≤ n, ∀ V ≤ U, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ G.obj (op V)), ∀ x ∈ V,
      ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
        ∃ h : (Δ[k] : SSet.{u}) ⟶ G.obj (op W),
          (SSet.boundary k).ι ≫ h = g ≫ G.map (homOfLE hWV).op) :
    Nonempty ((G.obj (op U)) _⦋0⦌) := by
  have hconn : IsLocallyConnective (openOfIic (U := U))
      ((Subtype.mono_coe (· ∈ Set.Iic U)).functor.op ⋙ G) n := by
    intro V k hk g
    choose W hWV hxW h hh using hloc k hk V.1 V.2 g
    refine ⟨V.1, fun x ↦ ⟨W x.1 x.2, (hWV x.1 x.2).trans V.2⟩, fun x ↦ hWV x.1 x.2, fun x hx ↦ ?_,
      fun x ↦ ⟨h x.1 x.2, hh x.1 x.2⟩⟩
    exact Set.mem_iUnion.2 ⟨⟨x.1, (mem_openOfIic _ _).1 hx⟩, (mem_openOfIic _ _).2 (hxW _ _)⟩
  obtain ⟨I, _, W, hW, ⟨η⟩⟩ := exists_coveringNerve_hom hU (isRefinableOpenBasis_openOfIic U)
    (rlp_monomorphisms_terminalFrom_bot (toOpen := id) rfl G (fun _ ↦ hG _) hs) hconn
  let T : Set (Opens X) := Set.ofPred fun V ↦ ∃ j, V ≤ (W j).1
  have hT : IsLowerSet T := fun _ _ h ⟨j, hj⟩ ↦ ⟨j, h.trans hj⟩
  have hTU : ∀ V ∈ T, V ≤ U := fun _ ⟨j, hj⟩ ↦ hj.trans (W j).2
  have hcov : openCoverCoverage id U T := fun x hx ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hW.ge (Set.mem_univ (⟨x, hx⟩ : U)))
    exact Set.mem_iUnion₂.2 ⟨(W j).1, ⟨j, le_rfl⟩, (mem_openOfIic _ _).1 hj⟩
  obtain ⟨l, -⟩ := (hs U T hT hTU hcov).exists_extension hG (s := fun j ↦ (W j).1)
    (fun _ ↦ Iff.rfl) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    { app _ := TypeCat.ofHom fun x ↦ x.2.elim
      naturality _ _ _ := by ext x; exact x.2.elim } (tensorOfRestriction η) fun V hV ↦ by
        ext m x
        exact x.2.2.elim
  exact ⟨SSet.yonedaEquiv l⟩

end Strict

/-! ### Sheaves of spaces -/

/-- **Sections of locally connective sheaves.** Let `E` be a sheaf of spaces on `X` and `U` an open
subset which is paracompact and normal and has covering dimension at most `n`. Suppose that for
`k ≤ n` maps from the boundary of the `k`-simplex to the sections of `E` over open subsets of `U`
extend locally to the simplex. Then `E` has a section over `U`. -/
theorem nonempty_sheafSections_of_local_boundary_fillers_le {X : Type u} [TopologicalSpace X]
    (E : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (U : Opens (ULift.{u + 1} X))
    [NormalSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)]
    [ParacompactSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)] {n : ℕ}
    (hU : HasCoveringDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U) n)
    (h : ∀ k ≤ n, ∀ V ≤ U, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections E V), ∀ x ∈ V,
      ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), x ∈ W ∧
        ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections E W,
          (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction E hWV) :
    Nonempty ((sheafSections E U) _⦋0⦌) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨G, hG, hs, e, e', he', he⟩ := exists_strictSheaf_edges E
  have hne := nonempty_obj_of_local_boundary_fillers_le hG
    ((isSimplicialPresheafSheaf_iff_isSheaf _ G hG).2 hs) hU fun k hk V hVU g x hx ↦ by
      obtain ⟨V, rfl⟩ := φ.surjective V
      exact exists_boundary_filler_of_sheafSections (hs := hs) (fun g ↦
        exists_local_boundary_filler_of_homMk_comp_eq_id he (h k hk V (φ.le_iff_le.1 hVU)) g hx) g
  rw [← sheafSections_strictPresheafDiagramOfSpace G hG hs] at hne
  exact hne.map ((sheafSectionsMap e' U).app (op ⦋0⦌))

/-- **Sections and fibres.** Let `f : F ⟶ G` be an `n`-connective morphism of sheaves of spaces and
`U` an open subset. Suppose that a sheaf `E` has a section over `U` as soon as, for `k ≤ n`, maps
from the boundary of the `k`-simplex to the sections of `E` over open subsets of `U` extend locally
to the simplex. Then `F(U) ⟶ G(U)` is surjective on path components. -/
theorem IsNConnective.surjective_mapπ₀_of_forall_nonempty_sheafSections {X : Type (u + 1)}
    [TopologicalSpace X] [Small.{u} X]
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) {U : Opens X}
    (hU : ∀ E : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      (∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n → ∀ V ≤ U,
        ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections E V), ∀ x ∈ V,
          ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections E W,
            (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction E hWV) →
      Nonempty ((sheafSections E U) _⦋0⦌)) :
    Function.Surjective (mapπ₀ (sheafSectionsMap f U)) := by
  intro c
  obtain ⟨s, rfl⟩ := π₀.mk_surjective c
  obtain ⟨E, hE, hsq⟩ := hf.exists_sheafFibre (U := U) s
  obtain ⟨a⟩ := hU E hE
  obtain ⟨T, hT, S, e₁, e₂, e₃, hS, h₁, h₂, h₃, h₄, hs⟩ := hsq U le_rfl
  have hsides : IsSquareWithSides S e₁ e₂ e₃ (sheafValueMap f U) := ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨mapπ₀ (spacesHom e₂).hom (π₀.mk a), ?_⟩
  have h : spacesπ₀.map (homMk e₃) (spacesπ₀.map (homMk e₁) (π₀.mk a)) =
      spacesπ₀.map (homMk (sheafValueMap f U)) (spacesπ₀.map (homMk e₂) (π₀.mk a)) :=
    ConcreteCategory.congr_hom ((spacesπ₀.map_comp _ _).symm.trans
      ((congrArg spacesπ₀.map hsides.homMk_comp_eq).trans (spacesπ₀.map_comp _ _))) (π₀.mk a)
  refine (spacesπ₀_map_homMk _ _).symm.trans ((congrArg _ (spacesπ₀_map_homMk _ _).symm).trans
    (h.symm.trans ((spacesπ₀_map_homMk _ _).trans ((hs _).trans ?_))))
  exact mapπ₀_sheafSectionsRestriction_refl G U _

/-- **Lifting sections in covering dimension at most `n`.** Let `f : F ⟶ G` be an `n`-connective
morphism of sheaves of spaces on `X`, and let `U` be an open subset which is paracompact and normal
and has covering dimension at most `n`. Then `F(U) ⟶ G(U)` is surjective on path components. -/
theorem IsNConnective.surjective_mapπ₀_of_hasCoveringDimLE {X : Type u} [TopologicalSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    {n : ℕ} (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f)
    (U : Opens (ULift.{u + 1} X))
    [NormalSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)]
    [ParacompactSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)]
    (hU : HasCoveringDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U) n) :
    Function.Surjective (mapπ₀ (sheafSectionsMap f U)) :=
  hf.surjective_mapπ₀_of_forall_nonempty_sheafSections fun E hE ↦
    nonempty_sheafSections_of_local_boundary_fillers_le E U hU fun k hk ↦
      hE k (by exact_mod_cast hk)

/-- **Lifting sections over a smallest neighbourhood.** Let `U` be the smallest open neighbourhood
of a point `x`. If `f : F ⟶ G` is an effective epimorphism of sheaves of spaces on `X`, or more
generally `0`-connective, then `F(U) ⟶ G(U)` is surjective on path components. -/
theorem IsNConnective.surjective_mapπ₀_of_forall_le {X : Type (u + 1)} [TopologicalSpace X]
    [Small.{u} X] {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective 0 f) {U : Opens X} {x : X} (hx : x ∈ U) (hU : ∀ W, x ∈ W → U ≤ W) :
    Function.Surjective (mapπ₀ (sheafSectionsMap f U)) :=
  hf.surjective_mapπ₀_of_forall_nonempty_sheafSections fun E hE ↦ by
    obtain ⟨W, hWU, hxW, φ, -⟩ := hE 0 le_rfl U le_rfl (boundaryZeroFrom _) x hx
    obtain rfl := le_antisymm hWU (hU W hxW)
    exact ⟨SSet.yonedaEquiv φ⟩

end HigherToposTheory
