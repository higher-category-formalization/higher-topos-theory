module

public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter4.StrictDiagramConeNerves
public import HigherToposTheory.Chapter6.BorelMooreHypercoverCounterexample
public import HigherToposTheory.Chapter7.ModuleSheafCohomologyComparison
public import HigherToposTheory.Chapter7.OpenExtensionByZero
import HigherToposTheory.Chapter1.InjectiveDiagramModel
import HigherToposTheory.Chapter1.RealizedKanComparison
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter4.BifibrantNerveSmallFullSubcategories
import all HigherToposTheory.Chapter4.BifibrantSmallFullLimitTransport
import all HigherToposTheory.Chapter4.DiscreteHomReplacement
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter4.FullSubcategoryLimitDetection
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import HigherToposTheory.Chapter4.StrictKanHomotopyColimitComparison
import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Topology.ShrinkingLemma

/-!
# Filtered-Union Descent for Borel–Moore Complexes on Compact Hausdorff Spaces

This module formalizes the filtered-union descent step (Unit B) toward **HTT Counterexample 6.5.4.8**
(Lurie, *Higher Topos Theory*, IAS April 2017 edition, printed pp. 685–686 / PDF pp. 703–704),
implementing Section 3 of `@Yonoha`'s ordinary covering-descent route on Hub `#3644`:

* `@Yonoha`, ordinary covering-descent route:
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8026802206>
* `@Yonoha`, native directed/binary dual-algebra controls:
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8030555986>

Mathematical reference cited in `#issuecomment-8026802206`: Schnürer–Soergel, *Locally proper maps*,
lemmas 10.2–10.4 and §§5.3–5.5 (ordinary abelian sheaf theory on compact Hausdorff spaces; no
unbounded proper base change or hyperdescent is used).

## Main Results

1. **Compact-Hausdorff filtered sections & softness**:
   * `exists_compact_eq_of_isFilteredColimit` and `exists_closed_lift_of_isFilteredColimit`:
     compact-subset germ agreement and closed-subset section lifting for filtered colimits of
     abelian sheaves on compact Hausdorff spaces, proved via Mathlib's `ShrinkingLemma`
     (`exists_subset_iUnion_closure_subset`).
   * `preservesColimitsOfShape_abelianGlobalSections` and
     `preservesColimitsOfShape_moduleGlobalSections`: global sections `Γ(X, -)` commute with
     filtered colimits of abelian and `R`-module sheaves on a compact Hausdorff space `X`.
   * `isSoft_of_isFilteredColimit` and `isSoft_of_isFilteredColimit_flasque`: filtered colimits
     of compact-soft (in particular, flasque) sheaves on a compact Hausdorff space are compact-soft.
2. **Soft-complex `Γ`-acyclicity**:
   * `exactAt_globalSections_of_isSoft`, `quasiIso_globalSections_of_isSoft_nat`,
     `quasiIso_ringModuleGlobalSections_of_forgottenIsSoft_nat`, and
     `subsingleton_moduleH_of_forgottenIsSoft`: every bounded-below quasi-isomorphism between
     compact-soft cochain complexes induces a quasi-isomorphism on global sections; for `R`-module
     sheaves, `k`-linear acyclicity in every characteristic follows from
     `HigherToposTheory.FlasqueCohomology.cohomologyComparison`.
3. **Filtered union of Borel–Moore cochain complexes**:
   * `isColimit_openExtensionCocone`: for a filtered diagram `U : J ⥤ Opens X` with union
     `⨆ j, U.obj j = V`, `colim_j K_{U_j} ≅ K_V` in `X.Sheaf (ModuleCat.{u} k)`.
   * `filteredGodementComplex`, `isSoft_forgotten_filteredGodementComplex`,
     `quasiIso_filteredGodementComparison`: `J^• = colim_j I^•(K_{U_j})` is a bounded-below
     compact-soft (`Γ`-acyclic) resolution of `K_V` with a canonical quasi-isomorphism to
     `I^•(K_V)`.
   * `quasiIso_borelMooreCochainCocone_desc` and `borelMooreCochainHomologyColimitIso`: the
     canonical comparison `colim_j C(U_j) ⟶ C(V)` is a quasi-isomorphism in
     `CochainComplex (ModuleCat.{u} k) ℕ`.
4. **Derived `∞`-categorical filtered colimit and dual limit in `ModCat k`**:
   * `exists_homotopyEquiv_of_quasiIso`, `weakEquivalence_mappingSimplicialSetPrecomp_of_quasiIso`,
     and `weakEquivalence_mappingSimplicialSetPostcomp_of_quasiIso`: over a field `k`, every
     quasi-isomorphism of chain complexes admits a chain homotopy inverse and induces Kan–Quillen
     weak equivalences on simplicial mapping spaces.
   * `isHomotopyLimit_mappingSimplicialSet_of_filtered_quasiIso`: via an explicit `ℕ`-step
     projective cell replacement of `F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ`, any filtered
     cocone whose comparison `colimit.desc F c` is a quasi-isomorphism induces a Kan–Quillen
     homotopy limit on contravariant mapping spaces `Map(-, W)`.
   * `modCatDiagramNerve`, `modCatCoconeNerve`, `modCatConeNerve`,
     `isColimitDiagram_modCat_of_forall_isHomotopyLimit`,
     `isLimitDiagram_modCat_of_forall_isHomotopyLimit`, and `isColimitDiagram_filtered_modCat`:
     small-full-subcategory reduction (HTT Theorem 4.2.4.1) lifting Hom-space homotopy limits to
     colimit and limit diagrams in `ModCat k`.
   * `cochainToChainFunctor`, `dualOfChain`, `mappingSimplicialSet_dualChainComplex_iso`,
     `isColimitDiagram_borelMooreCochain_filtered`, and `isLimitDiagram_borelMoore_filtered`:
     unconditional `LinearMap.flip` duality on simplicial mapping spaces (requiring no
     finite-dimensionality hypothesis) yields both the filtered colimit diagram
     `colim_j^{Mod(k)} C(U_j) ≃ C(V)` and the dual Borel–Moore filtered-union limit diagram
     `H_BM(V) ≃ lim_{j ∈ Jᵒᵖ}^{Mod(k)} H_BM(U_j)` in `ModCat k`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopCat TopologicalSpace
open HigherToposTheory.FlasqueCohomology HigherToposTheory.BorelMooreHypercoverCounterexample

namespace HigherToposTheory.BorelMooreFilteredDescent

universe u

/-! ### Section 1: Finite Cocones in Filtered Categories -/

section FilteredHelpers

variable {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]

/-- Any finite family of objects in a filtered category admits a common upper bound. -/
theorem exists_filtered_upper_bound {m : ℕ} (j : Fin m → J) :
    ∃ (j₀ : J) (_ : ∀ i : Fin m, j i ⟶ j₀), True := by
  induction m with
  | zero =>
    exact ⟨CategoryTheory.IsFiltered.nonempty.some, fun i ↦ i.elim0, trivial⟩
  | succ m ih =>
    obtain ⟨j₀, g, _⟩ := ih (fun i : Fin m ↦ j i.castSucc)
    let j₁ := CategoryTheory.IsFiltered.max j₀ (j (Fin.last m))
    refine ⟨j₁, fun i ↦ ?_, trivial⟩
    by_cases hi : i.1 < m
    · let i' : Fin m := ⟨i.1, hi⟩
      have heq : i'.castSucc = i := Fin.ext rfl
      exact eqToHom (congrArg j heq.symm) ≫ g i' ≫
        CategoryTheory.IsFiltered.leftToMax j₀ (j (Fin.last m))
    · have heq : Fin.last m = i := Fin.ext (by rw [Fin.val_last]; omega)
      exact eqToHom (congrArg j heq.symm) ≫
        CategoryTheory.IsFiltered.rightToMax j₀ (j (Fin.last m))

/-- Any finite family of morphisms `f i : j ⟶ k i` in a filtered category can be simultaneously
equalized into a single target morphism `f' : j ⟶ k'`. -/
theorem exists_filtered_common_hom {j : J} {m : ℕ} (k : Fin m → J) (f : ∀ i : Fin m, j ⟶ k i) :
    ∃ (k' : J) (g : ∀ i : Fin m, k i ⟶ k') (f' : j ⟶ k'), ∀ i : Fin m, f i ≫ g i = f' := by
  induction m with
  | zero =>
    exact ⟨j, fun i ↦ i.elim0, 𝟙 j, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨k₀, g₀, f₀, h₀⟩ := ih (fun i : Fin m ↦ k i.castSucc) (fun i : Fin m ↦ f i.castSucc)
    let a := CategoryTheory.IsFiltered.max k₀ (k (Fin.last m))
    let u₁ : j ⟶ a := f₀ ≫ CategoryTheory.IsFiltered.leftToMax k₀ (k (Fin.last m))
    let u₂ : j ⟶ a := f (Fin.last m) ≫ CategoryTheory.IsFiltered.rightToMax k₀ (k (Fin.last m))
    let k' := CategoryTheory.IsFiltered.coeq u₁ u₂
    let e : a ⟶ k' := CategoryTheory.IsFiltered.coeqHom u₁ u₂
    let f' : j ⟶ k' := u₁ ≫ e
    have heq : u₂ ≫ e = f' := (CategoryTheory.IsFiltered.coeq_condition u₁ u₂).symm
    have hEqComp : ∀ {p q : Fin (m + 1)} (hpq : p = q),
        f q ≫ eqToHom (congrArg k hpq.symm) = f p := by
      rintro p q rfl; simp
    refine ⟨k', fun i ↦ ?_, f', fun i ↦ ?_⟩
    · by_cases hi : i.1 < m
      · let i' : Fin m := ⟨i.1, hi⟩
        have hcast : i'.castSucc = i := Fin.ext rfl
        exact eqToHom (congrArg k hcast.symm) ≫ g₀ i' ≫
          CategoryTheory.IsFiltered.leftToMax k₀ (k (Fin.last m)) ≫ e
      · have hlast : Fin.last m = i := Fin.ext (by rw [Fin.val_last]; omega)
        exact eqToHom (congrArg k hlast.symm) ≫
          CategoryTheory.IsFiltered.rightToMax k₀ (k (Fin.last m)) ≫ e
    · by_cases hi : i.1 < m
      · simp only [hi, ↓reduceDIte]
        let i' : Fin m := ⟨i.1, hi⟩
        have hcast : i'.castSucc = i := Fin.ext rfl
        rw [← Category.assoc, hEqComp hcast, ← Category.assoc, h₀ i']
        simp only [f', u₁, Category.assoc]
      · simp only [hi, ↓reduceDIte]
        have hlast : Fin.last m = i := Fin.ext (by rw [Fin.val_last]; omega)
        rw [← Category.assoc, hEqComp hlast, ← Category.assoc]
        exact heq

end FilteredHelpers

/-! ### Section 2: Compact-Hausdorff Filtered Sections & Compact-Soft Stability -/

section CompactHausdorffFilteredSections

variable {X : TopCat.{u}}

private def stalkPreservesColimit {J : Type u} [SmallCategory J]
    {D : J ⥤ X.Sheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c) (x : X) :
    IsColimit ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapCocone c) := by
  classical
  have : (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).IsLeftAdjoint :=
    (stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{u}) x).isLeftAdjoint
  exact isColimitOfPreserves _ hc

private def stalkTypesColimit {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ X.Sheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c) (x : X) :
    IsColimit (((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) ⋙
      forget AddCommGrpCat.{u}).mapCocone c) :=
  isColimitOfPreserves (forget AddCommGrpCat.{u}) (stalkPreservesColimit hc x)

/-- Every section `s` of a filtered colimit sheaf `c.pt` over `U` locally lifts near any `x ∈ U`
to a section of `D.obj j` over some open neighborhood `V ≤ U` of `x`. -/
theorem exists_germ_lift_of_isFilteredColimit {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J]
    {D : J ⥤ X.Sheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c)
    {U : Opens X} (s : c.pt.1.obj (op U)) {x : X} (hx : x ∈ U) :
    ∃ (j : J) (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
      ∃ t : (D.obj j).1.obj (op V),
        (c.ι.app j).1.app (op V) t = c.pt.1.map (homOfLE hVU).op s := by
  have hcol := stalkTypesColimit hc x
  obtain ⟨j, ξ, hξ⟩ := Types.jointly_surjective_of_isColimit hcol
    (TopCat.Presheaf.germ c.pt.1 U x hx s)
  obtain ⟨W, hxW, w, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F := (D.obj j).1) (x := x) ξ
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (c.ι.app j).1
      (TopCat.Presheaf.germ (D.obj j).1 W x hxW w) =
    TopCat.Presheaf.germ c.pt.1 U x hx s at hξ
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hξ
  obtain ⟨V, hxV, hVW, hVU, heq⟩ := TopCat.Presheaf.germ_eq c.pt.1 _ _ _ _ _ hξ
  refine ⟨j, V, leOfHom hVU, hxV, (D.obj j).1.map hVW.op w, ?_⟩
  have hnat := ConcreteCategory.congr_hom ((c.ι.app j).1.naturality hVW.op) w
  simp only [ConcreteCategory.comp_apply] at hnat
  exact hnat.trans heq

/-- If two sections `s₁, s₂ ∈ (D.obj j)(U)` have the same germ in the filtered colimit `c.pt` at
`x ∈ U`, then they become equal on an open neighborhood `V ≤ U` of `x` at some later index `k`. -/
theorem exists_germ_eq_of_isFilteredColimit {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J]
    {D : J ⥤ X.Sheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c)
    {j : J} {U : Opens X} (s₁ s₂ : (D.obj j).1.obj (op U)) {x : X} (hx : x ∈ U)
    (heq : TopCat.Presheaf.germ c.pt.1 U x hx ((c.ι.app j).1.app (op U) s₁) =
      TopCat.Presheaf.germ c.pt.1 U x hx ((c.ι.app j).1.app (op U) s₂)) :
    ∃ (k : J) (f : j ⟶ k) (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
      (D.obj k).1.map (homOfLE hVU).op ((D.map f).1.app (op U) s₁) =
        (D.obj k).1.map (homOfLE hVU).op ((D.map f).1.app (op U) s₂) := by
  have hcol := stalkTypesColimit hc x
  have hstalkEq :
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) ⋙
        forget AddCommGrpCat.{u}).map (c.ι.app j)
          (TopCat.Presheaf.germ (D.obj j).1 U x hx s₁) =
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) ⋙
        forget AddCommGrpCat.{u}).map (c.ι.app j)
          (TopCat.Presheaf.germ (D.obj j).1 U x hx s₂) := by
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (c.ι.app j).1
        (TopCat.Presheaf.germ (D.obj j).1 U x hx s₁) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (c.ι.app j).1
        (TopCat.Presheaf.germ (D.obj j).1 U x hx s₂)
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact heq
  obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcol _ _).mp hstalkEq
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (D.map f).1
      (TopCat.Presheaf.germ (D.obj j).1 U x hx s₁) =
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (D.map f).1
      (TopCat.Presheaf.germ (D.obj j).1 U x hx s₂) at hf
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply] at hf
  obtain ⟨V, hxV, hVU₁, hVU₂, hVeq⟩ := TopCat.Presheaf.germ_eq (D.obj k).1 _ _ _ _ _ hf
  have h1 : hVU₁ = homOfLE (leOfHom hVU₁) := Subsingleton.elim _ _
  have h2 : hVU₂ = homOfLE (leOfHom hVU₁) := Subsingleton.elim _ _
  rw [h1, h2] at hVeq
  exact ⟨k, f, V, leOfHom hVU₁, hxV, hVeq⟩

/-- **Compact-subset section agreement**: If `K ⊆ U` is compact and two sections
`s₁, s₂ ∈ (D.obj j)(U)` agree at every germ of `K` in the filtered colimit `c.pt`, then they
become equal on an open neighborhood `W ≤ U` of `K` at some later stage `k`. -/
theorem exists_compact_eq_of_isFilteredColimit {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J]
    {D : J ⥤ X.Sheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c)
    {K : Set X} (hK : IsCompact K) {U : Opens X} (hKU : K ⊆ (U : Set X))
    {j : J} (s₁ s₂ : (D.obj j).1.obj (op U))
    (hagree : ∀ x (hx : x ∈ K),
      TopCat.Presheaf.germ c.pt.1 U x (hKU hx) ((c.ι.app j).1.app (op U) s₁) =
        TopCat.Presheaf.germ c.pt.1 U x (hKU hx) ((c.ι.app j).1.app (op U) s₂)) :
    ∃ (k : J) (f : j ⟶ k) (W : Opens X) (hWU : W ≤ U), K ⊆ (W : Set X) ∧
      (D.obj k).1.map (homOfLE hWU).op ((D.map f).1.app (op U) s₁) =
        (D.obj k).1.map (homOfLE hWU).op ((D.map f).1.app (op U) s₂) := by
  classical
  have hloc : ∀ x : K, ∃ (k : J) (f : j ⟶ k) (V : Opens X) (hVU : V ≤ U), x.1 ∈ V ∧
      (D.obj k).1.map (homOfLE hVU).op ((D.map f).1.app (op U) s₁) =
        (D.obj k).1.map (homOfLE hVU).op ((D.map f).1.app (op U) s₂) :=
    fun x ↦ exists_germ_eq_of_isFilteredColimit hc s₁ s₂ (hKU x.2) (hagree x.1 x.2)
  choose kx fx Vx hVxU hxVx hVxeq using hloc
  have hcov : K ⊆ ⋃ x : K, (Vx x : Set X) := fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxVx ⟨x, hx⟩⟩
  obtain ⟨Ffin, hFfin⟩ := hK.elim_finite_subcover (fun x : K ↦ (Vx x : Set X))
    (fun x ↦ (Vx x).2) hcov
  let m := Ffin.card
  let e : Ffin ≃ Fin m := Ffin.equivFin
  let ki : Fin m → J := fun i ↦ kx (e.symm i).1
  let fi : ∀ i : Fin m, j ⟶ ki i := fun i ↦ fx (e.symm i).1
  let Vi : Fin m → Opens X := fun i ↦ Vx (e.symm i).1
  have hViU : ∀ i : Fin m, Vi i ≤ U := fun i ↦ hVxU (e.symm i).1
  obtain ⟨k, gi, f, hfg⟩ := exists_filtered_common_hom ki fi
  let W : Opens X := iSup Vi
  have hWU : W ≤ U := iSup_le hViU
  have hKW : K ⊆ (W : Set X) := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFfin hx)
    exact Opens.mem_iSup.mpr ⟨e ⟨y, hyF⟩, by simpa [Vi] using hxy⟩
  refine ⟨k, f, W, hWU, hKW, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext (D.obj k).2
  intro x hxW
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxW
  refine ⟨Vi i, le_iSup Vi i, hxi, ?_⟩
  have hstep (s : (D.obj j).1.obj (op U)) :
      (D.obj k).1.map (homOfLE (le_iSup Vi i : Vi i ≤ W)).op
        ((D.obj k).1.map (homOfLE hWU).op ((D.map f).1.app (op U) s)) =
      (D.map (gi i)).1.app (op (Vi i))
        ((D.obj (ki i)).1.map (homOfLE (hViU i)).op ((D.map (fi i)).1.app (op U) s)) := by
    have hcomp : (D.obj k).1.map (homOfLE (le_iSup Vi i : Vi i ≤ W)).op
        ((D.obj k).1.map (homOfLE hWU).op ((D.map f).1.app (op U) s)) =
        (D.obj k).1.map (homOfLE (hViU i)).op ((D.map f).1.app (op U) s) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [hcomp, ← hfg i, D.map_comp]
    have hnat := ConcreteCategory.congr_hom
      ((D.map (gi i)).1.naturality (homOfLE (hViU i)).op) ((D.map (fi i)).1.app (op U) s)
    exact hnat.symm
  rw [hstep s₁, hstep s₂, hVxeq (e.symm i).1]

/-- **Closed-subset section lifting via Mathlib's `ShrinkingLemma`**: On a compact Hausdorff space
`X`, every section `s ∈ c.pt(U)` of a filtered colimit sheaf over an open neighborhood `U` of a
closed subset `K ⊆ X` lifts over some smaller open neighborhood `W ≤ U` of `K` to a section of
`D.obj k` at a single stage `k`. -/
theorem exists_closed_lift_of_isFilteredColimit [CompactSpace X] [T2Space X]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ X.Sheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c)
    {K : Set X} (hK : IsClosed K) {U : Opens X} (hKU : K ⊆ (U : Set X))
    (s : c.pt.1.obj (op U)) :
    ∃ (k : J) (W : Opens X) (hWU : W ≤ U), K ⊆ (W : Set X) ∧
      ∃ t : (D.obj k).1.obj (op W),
        (c.ι.app k).1.app (op W) t = c.pt.1.map (homOfLE hWU).op s := by
  classical
  have hloc : ∀ x : K, ∃ (j : J) (V : Opens X) (hVU : V ≤ U), x.1 ∈ V ∧
      ∃ t : (D.obj j).1.obj (op V),
        (c.ι.app j).1.app (op V) t = c.pt.1.map (homOfLE hVU).op s :=
    fun x ↦ exists_germ_lift_of_isFilteredColimit hc s (hKU x.2)
  choose jx Ux hUxU hxUx tx htx using hloc
  have hcov : K ⊆ ⋃ x : K, (Ux x : Set X) := fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxUx ⟨x, hx⟩⟩
  obtain ⟨Ffin, hFfin⟩ := hK.isCompact.elim_finite_subcover (fun x : K ↦ (Ux x : Set X))
    (fun x ↦ (Ux x).2) hcov
  let m := Ffin.card
  let e : Ffin ≃ Fin m := Ffin.equivFin
  let ji : Fin m → J := fun i ↦ jx (e.symm i).1
  let Ui : Fin m → Opens X := fun i ↦ Ux (e.symm i).1
  have hUiU : ∀ i : Fin m, Ui i ≤ U := fun i ↦ hUxU (e.symm i).1
  let ti : ∀ i : Fin m, (D.obj (ji i)).1.obj (op (Ui i)) := fun i ↦ tx (e.symm i).1
  have hti : ∀ i : Fin m, (c.ι.app (ji i)).1.app (op (Ui i)) (ti i) =
      c.pt.1.map (homOfLE (hUiU i)).op s := fun i ↦ htx (e.symm i).1
  obtain ⟨j₀, gi, _⟩ := exists_filtered_upper_bound ji
  let t0 : ∀ i : Fin m, (D.obj j₀).1.obj (op (Ui i)) :=
    fun i ↦ (D.map (gi i)).1.app (op (Ui i)) (ti i)
  have ht0 : ∀ i : Fin m, (c.ι.app j₀).1.app (op (Ui i)) (t0 i) =
      c.pt.1.map (homOfLE (hUiU i)).op s := by
    intro i
    have hw := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun α : D.obj (ji i) ⟶ c.pt ↦ α.1) (c.w (gi i))) (op (Ui i)))
      (ti i)
    exact hw.trans (hti i)
  have hcovFin : K ⊆ ⋃ i : Fin m, (Ui i : Set X) := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFfin hx)
    exact Set.mem_iUnion.mpr ⟨e ⟨y, hyF⟩, by simpa [Ui] using hxy⟩
  obtain ⟨ViSet, hKsubVi, hViOpen, hViClos⟩ := exists_subset_iUnion_closure_subset hK
    (fun i : Fin m ↦ (Ui i).2) (fun _ _ ↦ Set.toFinite _) hcovFin
  let Vi : Fin m → Opens X := fun i ↦ ⟨ViSet i, hViOpen i⟩
  have hViUi : ∀ i : Fin m, Vi i ≤ Ui i := fun i _ hx ↦ hViClos i (subset_closure hx)
  have hpair : ∀ p : Fin m × Fin m,
      ∃ (kp : J) (fp : j₀ ⟶ kp) (Op : Opens X) (hOp : Op ≤ Ui p.1 ⊓ Ui p.2),
        closure (ViSet p.1) ∩ closure (ViSet p.2) ⊆ (Op : Set X) ∧
        (D.obj kp).1.map (homOfLE hOp).op
            ((D.map fp).1.app (op (Ui p.1 ⊓ Ui p.2))
              ((D.obj j₀).1.map (homOfLE inf_le_left).op (t0 p.1))) =
          (D.obj kp).1.map (homOfLE hOp).op
            ((D.map fp).1.app (op (Ui p.1 ⊓ Ui p.2))
              ((D.obj j₀).1.map (homOfLE inf_le_right).op (t0 p.2))) := by
    rintro ⟨r, p⟩
    have hKrp : IsCompact (closure (ViSet r) ∩ closure (ViSet p)) :=
      (isClosed_closure.inter isClosed_closure).isCompact
    have hsub : closure (ViSet r) ∩ closure (ViSet p) ⊆ ((Ui r ⊓ Ui p : Opens X) : Set X) :=
      fun x hx ↦ ⟨hViClos r hx.1, hViClos p hx.2⟩
    refine exists_compact_eq_of_isFilteredColimit hc hKrp hsub
      ((D.obj j₀).1.map (homOfLE inf_le_left).op (t0 r))
      ((D.obj j₀).1.map (homOfLE inf_le_right).op (t0 p)) ?_
    intro x hx
    have hn1 : (c.ι.app j₀).1.app (op (Ui r ⊓ Ui p))
        ((D.obj j₀).1.map (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op (t0 r)) =
        c.pt.1.map (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op
          ((c.ι.app j₀).1.app (op (Ui r)) (t0 r)) :=
      ConcreteCategory.congr_hom
        ((c.ι.app j₀).1.naturality (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op) (t0 r)
    have hn2 : (c.ι.app j₀).1.app (op (Ui r ⊓ Ui p))
        ((D.obj j₀).1.map (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op (t0 p)) =
        c.pt.1.map (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op
          ((c.ι.app j₀).1.app (op (Ui p)) (t0 p)) :=
      ConcreteCategory.congr_hom
        ((c.ι.app j₀).1.naturality (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op) (t0 p)
    have hL : (c.ι.app j₀).1.app (op (Ui r ⊓ Ui p))
        ((D.obj j₀).1.map (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op (t0 r)) =
        c.pt.1.map (homOfLE ((inf_le_left : Ui r ⊓ Ui p ≤ Ui r).trans (hUiU r))).op s := by
      rw [hn1, ht0 r, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    have hR : (c.ι.app j₀).1.app (op (Ui r ⊓ Ui p))
        ((D.obj j₀).1.map (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op (t0 p)) =
        c.pt.1.map (homOfLE ((inf_le_right : Ui r ⊓ Ui p ≤ Ui p).trans (hUiU p))).op s := by
      rw [hn2, ht0 p, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [hL, hR]
  choose kpair fpair Opair hOpair hKsubOpair hpairEq using hpair
  let eProd : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
  obtain ⟨k, gpair, f, hfg⟩ := exists_filtered_common_hom
    (fun idx : Fin (m * m) ↦ kpair (eProd.symm idx))
    (fun idx : Fin (m * m) ↦ fpair (eProd.symm idx))
  let W : Opens X := iSup Vi
  have hWU : W ≤ U := iSup_le fun i ↦ (hViUi i).trans (hUiU i)
  have hKW : K ⊆ (W : Set X) := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hKsubVi hx)
    exact Opens.mem_iSup.mpr ⟨i, hxi⟩
  let tk : ∀ i : Fin m, (D.obj k).1.obj (op (Vi i)) :=
    fun i ↦ (D.obj k).1.map (homOfLE (hViUi i)).op ((D.map f).1.app (op (Ui i)) (t0 i))
  have hcompat : TopCat.Presheaf.IsCompatible (D.obj k).1 Vi tk := by
    intro r p
    let idx := eProd (r, p)
    have hsymm : eProd.symm idx = (r, p) := eProd.symm_apply_apply (r, p)
    have hVrp : Vi r ⊓ Vi p ≤ Opair (r, p) :=
      fun x hx ↦ hKsubOpair (r, p) ⟨subset_closure hx.1, subset_closure hx.2⟩
    let g' : kpair (r, p) ⟶ k := eqToHom (congrArg kpair hsymm.symm) ≫ gpair idx
    have hfg' : fpair (r, p) ≫ g' = f := by
      have hgen : ∀ (q : Fin m × Fin m) (hq : q = (r, p)) (g : kpair q ⟶ k),
          fpair q ≫ g = f → fpair (r, p) ≫ eqToHom (congrArg kpair hq.symm) ≫ g = f := by
        rintro _ rfl g hg; simpa using hg
      exact hgen (eProd.symm idx) hsymm (gpair idx) (hfg idx)
    have hstepLeft : (D.obj k).1.map ((Vi r).infLELeft (Vi p)).op (tk r) =
        (D.obj k).1.map (homOfLE hVrp).op
          ((D.map g').1.app (op (Opair (r, p)))
            ((D.obj (kpair (r, p))).1.map (homOfLE (hOpair (r, p))).op
              ((D.map (fpair (r, p))).1.app (op (Ui r ⊓ Ui p))
                ((D.obj j₀).1.map (homOfLE inf_le_left).op (t0 r))))) := by
      have h1 : (D.obj k).1.map ((Vi r).infLELeft (Vi p)).op (tk r) =
          (D.obj k).1.map (homOfLE hVrp).op
            ((D.obj k).1.map (homOfLE (hOpair (r, p))).op
              ((D.map f).1.app (op (Ui r ⊓ Ui p))
                ((D.obj j₀).1.map (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op (t0 r)))) := by
        dsimp only [tk]
        have hn : (D.map f).1.app (op (Ui r ⊓ Ui p))
            ((D.obj j₀).1.map (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op (t0 r)) =
            (D.obj k).1.map (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op
              ((D.map f).1.app (op (Ui r)) (t0 r)) :=
          ConcreteCategory.congr_hom
            ((D.map f).1.naturality (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op) (t0 r)
        rw [hn]
        simp only [← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp]
        rfl
      rw [h1, ← hfg', D.map_comp]
      have hn2 := ConcreteCategory.congr_hom
        ((D.map g').1.naturality (homOfLE (hOpair (r, p))).op)
        ((D.map (fpair (r, p))).1.app (op (Ui r ⊓ Ui p))
          ((D.obj j₀).1.map (homOfLE (inf_le_left : Ui r ⊓ Ui p ≤ Ui r)).op (t0 r)))
      exact congrArg ((D.obj k).1.map (homOfLE hVrp).op) hn2.symm
    have hstepRight : (D.obj k).1.map ((Vi r).infLERight (Vi p)).op (tk p) =
        (D.obj k).1.map (homOfLE hVrp).op
          ((D.map g').1.app (op (Opair (r, p)))
            ((D.obj (kpair (r, p))).1.map (homOfLE (hOpair (r, p))).op
              ((D.map (fpair (r, p))).1.app (op (Ui r ⊓ Ui p))
                ((D.obj j₀).1.map (homOfLE inf_le_right).op (t0 p))))) := by
      have h1 : (D.obj k).1.map ((Vi r).infLERight (Vi p)).op (tk p) =
          (D.obj k).1.map (homOfLE hVrp).op
            ((D.obj k).1.map (homOfLE (hOpair (r, p))).op
              ((D.map f).1.app (op (Ui r ⊓ Ui p))
                ((D.obj j₀).1.map (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op (t0 p)))) := by
        dsimp only [tk]
        have hn : (D.map f).1.app (op (Ui r ⊓ Ui p))
            ((D.obj j₀).1.map (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op (t0 p)) =
            (D.obj k).1.map (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op
              ((D.map f).1.app (op (Ui p)) (t0 p)) :=
          ConcreteCategory.congr_hom
            ((D.map f).1.naturality (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op) (t0 p)
        rw [hn]
        simp only [← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp]
        rfl
      rw [h1, ← hfg', D.map_comp]
      have hn2 := ConcreteCategory.congr_hom
        ((D.map g').1.naturality (homOfLE (hOpair (r, p))).op)
        ((D.map (fpair (r, p))).1.app (op (Ui r ⊓ Ui p))
          ((D.obj j₀).1.map (homOfLE (inf_le_right : Ui r ⊓ Ui p ≤ Ui p)).op (t0 p)))
      exact congrArg ((D.obj k).1.map (homOfLE hVrp).op) hn2.symm
    rw [hstepLeft, hstepRight, hpairEq (r, p)]
  obtain ⟨t, ht, _⟩ := (D.obj k).existsUnique_gluing' Vi W (fun i ↦ homOfLE (le_iSup Vi i)) le_rfl tk hcompat
  refine ⟨k, W, hWU, hKW, t, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext c.pt.2
  intro x hxW
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxW
  refine ⟨Vi i, le_iSup Vi i, hxi, ?_⟩
  have hn1 : (c.ι.app k).1.app (op (Vi i)) ((D.obj k).1.map (homOfLE (le_iSup Vi i : Vi i ≤ W)).op t) =
      c.pt.1.map (homOfLE (le_iSup Vi i : Vi i ≤ W)).op ((c.ι.app k).1.app (op W) t) :=
    ConcreteCategory.congr_hom ((c.ι.app k).1.naturality (homOfLE (le_iSup Vi i : Vi i ≤ W)).op) t
  have hn2 : (c.ι.app k).1.app (op (Vi i))
      ((D.obj k).1.map (homOfLE (hViUi i)).op ((D.map f).1.app (op (Ui i)) (t0 i))) =
      c.pt.1.map (homOfLE (hViUi i)).op ((c.ι.app k).1.app (op (Ui i)) ((D.map f).1.app (op (Ui i)) (t0 i))) :=
    ConcreteCategory.congr_hom ((c.ι.app k).1.naturality (homOfLE (hViUi i)).op)
      ((D.map f).1.app (op (Ui i)) (t0 i))
  have hcw : (c.ι.app k).1.app (op (Ui i)) ((D.map f).1.app (op (Ui i)) (t0 i)) =
      (c.ι.app j₀).1.app (op (Ui i)) (t0 i) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun α : D.obj j₀ ⟶ c.pt ↦ α.1) (c.w f)) (op (Ui i))) (t0 i)
  rw [← hn1, ht i]
  dsimp only [tk]
  rw [hn2, hcw, ht0 i]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Global sections functor `Γ(X, -) : X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u}`. -/
abbrev abelianGlobalSections (X : TopCat.{u}) : X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op (⊤ : Opens X))

/-- On a compact Hausdorff space `X`, `Γ(X, -)` preserves filtered colimits of abelian sheaves:
`colim_j Γ(X, D j) ≅ Γ(X, colim_j D j)`. -/
theorem preservesColimitsOfShape_abelianGlobalSections [CompactSpace X] [T2Space X]
    (J : Type u) [SmallCategory J] [CategoryTheory.IsFiltered J] :
    PreservesColimitsOfShape J (abelianGlobalSections X) where
  preservesColimit {D} :=
    { preserves := fun {c} hc ↦ by
        let G := abelianGlobalSections X
        let coc := G.mapCocone c
        have hbij : Function.Bijective ((colimit.isColimit (D ⋙ G)).desc coc).hom := by
          constructor
          · intro a b hab
            obtain ⟨j₁, s₁, rfl⟩ := Types.jointly_surjective_of_isColimit
              (isColimitOfPreserves (forget AddCommGrpCat.{u}) (colimit.isColimit (D ⋙ G))) a
            obtain ⟨j₂, s₂, rfl⟩ := Types.jointly_surjective_of_isColimit
              (isColimitOfPreserves (forget AddCommGrpCat.{u}) (colimit.isColimit (D ⋙ G))) b
            let s₁g : (D.obj j₁).1.obj (op ⊤) := s₁
            let s₂g : (D.obj j₂).1.obj (op ⊤) := s₂
            let j₀ := CategoryTheory.IsFiltered.max j₁ j₂
            let u₁ : j₁ ⟶ j₀ := CategoryTheory.IsFiltered.leftToMax j₁ j₂
            let u₂ : j₂ ⟶ j₀ := CategoryTheory.IsFiltered.rightToMax j₁ j₂
            let s₁' : (D.obj j₀).1.obj (op ⊤) := (D.map u₁).1.app (op ⊤) s₁g
            let s₂' : (D.obj j₀).1.obj (op ⊤) := (D.map u₂).1.app (op ⊤) s₂g
            have ha' : (((forget AddCommGrpCat.{u}).mapCocone (colimit.cocone (D ⋙ G))).ι.app j₁) s₁ =
                (colimit.ι (D ⋙ G) j₀).hom s₁' := by
              have hw := ConcreteCategory.congr_hom (colimit.w (D ⋙ G) u₁) s₁g
              exact hw.symm
            have hb' : (((forget AddCommGrpCat.{u}).mapCocone (colimit.cocone (D ⋙ G))).ι.app j₂) s₂ =
                (colimit.ι (D ⋙ G) j₀).hom s₂' := by
              have hw := ConcreteCategory.congr_hom (colimit.w (D ⋙ G) u₂) s₂g
              exact hw.symm
            rw [ha', hb'] at hab ⊢
            have hdesc : ∀ s : (D.obj j₀).1.obj (op ⊤),
                ((colimit.isColimit (D ⋙ G)).desc coc).hom ((colimit.ι (D ⋙ G) j₀).hom s) =
                  (c.ι.app j₀).1.app (op ⊤) s :=
              fun s ↦ ConcreteCategory.congr_hom (colimit.ι_desc coc j₀) s
            rw [hdesc s₁', hdesc s₂'] at hab
            obtain ⟨k, f, W, _, hWuniv, hWeq⟩ := exists_compact_eq_of_isFilteredColimit hc
              isCompact_univ (U := (⊤ : Opens X)) (Set.Subset.refl _) s₁' s₂' (fun x _ ↦ by rw [hab])
            have hWtop : W = ⊤ := Opens.ext (Set.eq_univ_of_univ_subset hWuniv)
            subst hWtop
            have hfeq : (D.map f).1.app (op ⊤) s₁' = (D.map f).1.app (op ⊤) s₂' := by
              simpa using hWeq
            have hw1 := ConcreteCategory.congr_hom (colimit.w (D ⋙ G) f) s₁'
            have hw2 := ConcreteCategory.congr_hom (colimit.w (D ⋙ G) f) s₂'
            exact hw1.symm.trans ((congrArg (colimit.ι (D ⋙ G) k).hom hfeq).trans hw2)
          · intro s
            obtain ⟨k, W, _, hWuniv, t, ht⟩ := exists_closed_lift_of_isFilteredColimit hc
              isClosed_univ (U := (⊤ : Opens X)) (Set.Subset.refl _) s
            have hWtop : W = ⊤ := Opens.ext (Set.eq_univ_of_univ_subset hWuniv)
            subst hWtop
            refine ⟨(colimit.ι (D ⋙ G) k).hom t, ?_⟩
            have hdesc := ConcreteCategory.congr_hom (colimit.ι_desc coc k) t
            exact hdesc.trans (by
              change (c.ι.app k).1.app (op ⊤) t = s
              simpa using ht)
        have : IsIso ((colimit.isColimit (D ⋙ G)).desc coc) :=
          (ConcreteCategory.isIso_iff_bijective ((colimit.isColimit (D ⋙ G)).desc coc)).mpr hbij
        exact ⟨IsColimit.ofPointIso (colimit.isColimit (D ⋙ G))⟩ }

/-- Canonical isomorphism `colim_j Γ(X, D j) ≅ Γ(X, colim_j D j)` for abelian sheaves on a
compact Hausdorff space `X`. -/
def abelianGlobalSectionsColimitIso [CompactSpace X] [T2Space X]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (D : J ⥤ X.Sheaf AddCommGrpCat.{u}) :
    colimit (D ⋙ abelianGlobalSections X) ≅ (abelianGlobalSections X).obj (colimit D) :=
  have := preservesColimitsOfShape_abelianGlobalSections (X := X) J
  (preservesColimitIso (abelianGlobalSections X) D).symm

/-- Global sections functor on `R`-module sheaves over `X` taking values in `ModuleCat.{u} R`
(generalizing `moduleGlobalSections` from fields to arbitrary commutative rings). -/
def ringModuleGlobalSections (X : TopCat.{u}) (R : Type u) [CommRing R] :
    X.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} R where
  obj F := F.1.obj (op ⊤)
  map f := f.1.app (op ⊤)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (X : TopCat.{u}) (R : Type u) [CommRing R] :
    (ringModuleGlobalSections X R).Additive where
  map_add := rfl

/-- On a compact Hausdorff space `X`, global sections of `R`-module sheaves commute with filtered
colimits: `colim_j Γ(X, D j) ≅ Γ(X, colim_j D j)`. -/
theorem preservesColimitsOfShape_ringModuleGlobalSections [CompactSpace X] [T2Space X]
    (R : Type u) [CommRing R] (J : Type u) [SmallCategory J] [CategoryTheory.IsFiltered J] :
    PreservesColimitsOfShape J (ringModuleGlobalSections X R) where
  preservesColimit {D} :=
    { preserves := fun {c} hc ↦ by
        have := preservesColimitsOfShape_abelianGlobalSections (X := X) J
        let U := underlyingAdditive R
        let F := forgetScalars X R
        have hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
        have hcGF : IsColimit ((F ⋙ abelianGlobalSections X).mapCocone c) :=
          isColimitOfPreserves (abelianGlobalSections X) hcF
        have hcU : IsColimit (U.mapCocone ((ringModuleGlobalSections X R).mapCocone c)) := by
          exact hcGF
        have hcColU : IsColimit (U.mapCocone (colimit.cocone (D ⋙ ringModuleGlobalSections X R))) :=
          isColimitOfPreserves U (colimit.isColimit (D ⋙ ringModuleGlobalSections X R))
        have hmapDesc : U.map ((colimit.isColimit (D ⋙ ringModuleGlobalSections X R)).desc
            ((ringModuleGlobalSections X R).mapCocone c)) =
            (hcColU.coconePointUniqueUpToIso hcU).hom := by
          apply hcColU.hom_ext
          intro j
          rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
          change U.map (colimit.ι (D ⋙ ringModuleGlobalSections X R) j) ≫
            U.map ((colimit.isColimit (D ⋙ ringModuleGlobalSections X R)).desc
              ((ringModuleGlobalSections X R).mapCocone c)) = _
          rw [← U.map_comp]
          exact congrArg U.map ((colimit.isColimit (D ⋙ ringModuleGlobalSections X R)).fac
            ((ringModuleGlobalSections X R).mapCocone c) j)
        have : IsIso (U.map ((colimit.isColimit (D ⋙ ringModuleGlobalSections X R)).desc
            ((ringModuleGlobalSections X R).mapCocone c))) := by
          rw [hmapDesc]; infer_instance
        have : IsIso ((colimit.isColimit (D ⋙ ringModuleGlobalSections X R)).desc
            ((ringModuleGlobalSections X R).mapCocone c)) :=
          isIso_of_reflects_iso _ U
        exact ⟨IsColimit.ofPointIso (colimit.isColimit (D ⋙ ringModuleGlobalSections X R))⟩ }

/-- Specialization of `preservesColimitsOfShape_ringModuleGlobalSections` to the Book's
`moduleGlobalSections X k` over a field `k`. -/
theorem preservesColimitsOfShape_moduleGlobalSections [CompactSpace X] [T2Space X]
    (k : Type u) [Field k] (J : Type u) [SmallCategory J] [CategoryTheory.IsFiltered J] :
    PreservesColimitsOfShape J (moduleGlobalSections X k) :=
  preservesColimitsOfShape_ringModuleGlobalSections k J

/-- Canonical `k`-linear isomorphism `colim_j Γ(X, D j) ≅ Γ(X, colim_j D j)` for a filtered
diagram `D` of `k`-module sheaves on a compact Hausdorff space `X`. -/
def moduleGlobalSectionsColimitIso [CompactSpace X] [T2Space X] {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (D : J ⥤ X.Sheaf (ModuleCat.{u} k)) :
    colimit (D ⋙ moduleGlobalSections X k) ≅ (moduleGlobalSections X k).obj (colimit D) :=
  have := preservesColimitsOfShape_moduleGlobalSections (X := X) k J
  (preservesColimitIso (moduleGlobalSections X k) D).symm

/-- **Filtered colimits of compact-soft sheaves are compact-soft** on a compact Hausdorff space
`X`: represent a section over a closed set at one stage via `exists_closed_lift_of_isFilteredColimit`,
extend globally at that stage, and push forward to the colimit. -/
theorem isSoft_of_isFilteredColimit [CompactSpace X] [T2Space X]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ X.Sheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c)
    (hsoft : ∀ j : J, IsSoft (D.obj j)) :
    IsSoft c.pt := by
  intro C hC U hCU s
  obtain ⟨k, W, hWU, hCW, t, ht⟩ := exists_closed_lift_of_isFilteredColimit hc hC hCU s
  obtain ⟨W', hW'W, hCW', tGlob, htGlob⟩ := hsoft k C hC W hCW t
  refine ⟨W', hW'W.trans hWU, hCW', (c.ι.app k).1.app (op ⊤) tGlob, ?_⟩
  have hn1 : (c.ι.app k).1.app (op W') ((D.obj k).1.map (homOfLE (le_top : W' ≤ ⊤)).op tGlob) =
      c.pt.1.map (homOfLE (le_top : W' ≤ ⊤)).op ((c.ι.app k).1.app (op ⊤) tGlob) :=
    ConcreteCategory.congr_hom ((c.ι.app k).1.naturality (homOfLE (le_top : W' ≤ ⊤)).op) tGlob
  have hn2 : (c.ι.app k).1.app (op W') ((D.obj k).1.map (homOfLE hW'W).op t) =
      c.pt.1.map (homOfLE hW'W).op ((c.ι.app k).1.app (op W) t) :=
    ConcreteCategory.congr_hom ((c.ι.app k).1.naturality (homOfLE hW'W).op) t
  rw [← hn1, htGlob, hn2, ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Filtered colimits of flasque abelian sheaves on a compact Hausdorff space are compact-soft. -/
theorem isSoft_of_isFilteredColimit_flasque [CompactSpace X] [T2Space X]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ X.Sheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c)
    (hfl : ∀ j : J, TopCat.Sheaf.IsFlasque (D.obj j)) :
    IsSoft c.pt :=
  isSoft_of_isFilteredColimit hc fun j ↦ by
    have := hfl j
    exact isSoft_of_isFlasque (D.obj j)

/-- Filtered colimits of flasque `R`-module sheaves on a compact Hausdorff space remain
compact-soft after `forgetScalars X R`. -/
theorem isSoft_forgotten_of_isFilteredColimit_flasque [CompactSpace X] [T2Space X]
    {R : Type u} [CommRing R] {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ X.Sheaf (ModuleCat.{u} R)} {c : Cocone D} (hc : IsColimit c)
    (hfl : ∀ j : J, TopCat.Sheaf.IsFlasque (D.obj j)) :
    IsSoft ((forgetScalars X R).obj c.pt) :=
  isSoft_of_isFilteredColimit_flasque (isColimitOfPreserves (forgetScalars X R) hc) fun j ↦
    (forgetScalars_isFlasque_iff X R (D.obj j)).2 (hfl j)

end CompactHausdorffFilteredSections

/-! ### Section 3: Compact-Soft Acyclicity & Bounded-Below Complex Comparison -/

section SoftComplexAcyclicity

variable {X : TopCat.{u}}

/-- Any zero abelian sheaf is compact-soft. -/
theorem isSoft_of_isZero (F : X.Sheaf AddCommGrpCat.{u}) (hF : IsZero F) : IsSoft F := by
  intro C _ U hCU s
  refine ⟨U, le_rfl, hCU, 0, ?_⟩
  have hU0 : IsZero (F.1.obj (op U)) :=
    ((CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)).map_isZero hF
  have hz : ∀ a : F.1.obj (op U), a = 0 := fun a ↦ by
    have h := ConcreteCategory.congr_hom (hU0.eq_of_tgt (𝟙 (F.1.obj (op U))) 0) a
    simpa using h
  exact (hz _).trans (hz _).symm

/-- Compact-softness is invariant under isomorphism of abelian sheaves. -/
theorem isSoft_of_iso {A B : X.Sheaf AddCommGrpCat.{u}} (e : A ≅ B) (hB : IsSoft B) : IsSoft A := by
  intro C hC U hCU s
  obtain ⟨W, hWU, hCW, t, ht⟩ := hB C hC U hCU (e.hom.1.app (op U) s)
  refine ⟨W, hWU, hCW, e.inv.1.app (op ⊤) t, ?_⟩
  have hn1 := ConcreteCategory.congr_hom (e.inv.1.naturality (homOfLE (le_top : W ≤ ⊤)).op) t
  have hn2 := ConcreteCategory.congr_hom (e.inv.1.naturality (homOfLE hWU).op) (e.hom.1.app (op U) s)
  have hinv : e.inv.1.app (op U) (e.hom.1.app (op U) s) = s := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun α : A ⟶ A ↦ α.1) e.hom_inv_id) (op U)) s
    exact h
  simp only [ConcreteCategory.comp_apply] at hn1 hn2
  rw [← hn1, ht, hn2, hinv]

/-- Binary biproducts of compact-soft sheaves on a compact Hausdorff space are compact-soft. -/
theorem isSoft_biprod [CompactSpace X] [T2Space X]
    {A B : X.Sheaf AddCommGrpCat.{u}} (hA : IsSoft A) (hB : IsSoft B) : IsSoft (A ⊞ B) := by
  intro C hC U hCU s
  obtain ⟨W₁, hW₁U, hCW₁, t₁, ht₁⟩ := hA C hC U hCU ((biprod.fst : A ⊞ B ⟶ A).1.app (op U) s)
  obtain ⟨W₂, hW₂U, hCW₂, t₂, ht₂⟩ := hB C hC U hCU ((biprod.snd : A ⊞ B ⟶ B).1.app (op U) s)
  let W : Opens X := W₁ ⊓ W₂
  have hWU : W ≤ U := inf_le_left.trans hW₁U
  have hCW : C ⊆ (W : Set X) := fun x hx ↦ ⟨hCW₁ hx, hCW₂ hx⟩
  let t : (A ⊞ B).1.obj (op ⊤) :=
    (biprod.inl : A ⟶ A ⊞ B).1.app (op ⊤) t₁ + (biprod.inr : B ⟶ A ⊞ B).1.app (op ⊤) t₂
  refine ⟨W, hWU, hCW, t, ?_⟩
  have hcheck (p : (A ⊞ B).1.obj (op W))
      (h1 : (biprod.fst : A ⊞ B ⟶ A).1.app (op W) p = 0)
      (h2 : (biprod.snd : A ⊞ B ⟶ B).1.app (op W) p = 0) : p = 0 := by
    have htot := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun α : A ⊞ B ⟶ A ⊞ B ↦ α.1)
        (biprod.total (X := A) (Y := B))) (op W)) p
    change (biprod.inl : A ⟶ A ⊞ B).1.app (op W) ((biprod.fst : A ⊞ B ⟶ A).1.app (op W) p) +
        (biprod.inr : B ⟶ A ⊞ B).1.app (op W) ((biprod.snd : A ⊞ B ⟶ B).1.app (op W) p) = p at htot
    rw [h1, h2, map_zero, map_zero, add_zero] at htot
    exact htot.symm
  apply sub_eq_zero.mp
  apply hcheck
  · rw [map_sub]
    apply sub_eq_zero.mpr
    have hnF : (biprod.fst : A ⊞ B ⟶ A).1.app (op W)
        ((A ⊞ B).1.map (homOfLE (le_top : W ≤ ⊤)).op t) =
        A.1.map (homOfLE (le_top : W ≤ ⊤)).op ((biprod.fst : A ⊞ B ⟶ A).1.app (op ⊤) t) :=
      ConcreteCategory.congr_hom
        ((biprod.fst : A ⊞ B ⟶ A).1.naturality (homOfLE (le_top : W ≤ ⊤)).op) t
    have hnFs : (biprod.fst : A ⊞ B ⟶ A).1.app (op W) ((A ⊞ B).1.map (homOfLE hWU).op s) =
        A.1.map (homOfLE hWU).op ((biprod.fst : A ⊞ B ⟶ A).1.app (op U) s) :=
      ConcreteCategory.congr_hom ((biprod.fst : A ⊞ B ⟶ A).1.naturality (homOfLE hWU).op) s
    have hft : (biprod.fst : A ⊞ B ⟶ A).1.app (op ⊤) t = t₁ := by
      dsimp only [t]
      rw [map_add]
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun α : A ⟶ A ↦ α.1) (biprod.inl_fst (X := A) (Y := B))) (op ⊤)) t₁
      have h2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun α : B ⟶ A ↦ α.1) (biprod.inr_fst (X := A) (Y := B))) (op ⊤)) t₂
      change (biprod.fst : A ⊞ B ⟶ A).1.app (op ⊤) ((biprod.inl : A ⟶ A ⊞ B).1.app (op ⊤) t₁) = t₁ at h1
      change (biprod.fst : A ⊞ B ⟶ A).1.app (op ⊤) ((biprod.inr : B ⟶ A ⊞ B).1.app (op ⊤) t₂) = 0 at h2
      rw [h1, h2, add_zero]
    rw [hnF, hnFs, hft]
    have hcomp1 : A.1.map (homOfLE (le_top : W ≤ ⊤)).op t₁ =
        A.1.map (homOfLE (inf_le_left : W ≤ W₁)).op (A.1.map (homOfLE (le_top : W₁ ≤ ⊤)).op t₁) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [hcomp1, ht₁, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  · rw [map_sub]
    apply sub_eq_zero.mpr
    have hnS : (biprod.snd : A ⊞ B ⟶ B).1.app (op W)
        ((A ⊞ B).1.map (homOfLE (le_top : W ≤ ⊤)).op t) =
        B.1.map (homOfLE (le_top : W ≤ ⊤)).op ((biprod.snd : A ⊞ B ⟶ B).1.app (op ⊤) t) :=
      ConcreteCategory.congr_hom
        ((biprod.snd : A ⊞ B ⟶ B).1.naturality (homOfLE (le_top : W ≤ ⊤)).op) t
    have hnSs : (biprod.snd : A ⊞ B ⟶ B).1.app (op W) ((A ⊞ B).1.map (homOfLE hWU).op s) =
        B.1.map (homOfLE hWU).op ((biprod.snd : A ⊞ B ⟶ B).1.app (op U) s) :=
      ConcreteCategory.congr_hom ((biprod.snd : A ⊞ B ⟶ B).1.naturality (homOfLE hWU).op) s
    have hst : (biprod.snd : A ⊞ B ⟶ B).1.app (op ⊤) t = t₂ := by
      dsimp only [t]
      rw [map_add]
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun α : A ⟶ B ↦ α.1) (biprod.inl_snd (X := A) (Y := B))) (op ⊤)) t₁
      have h2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun α : B ⟶ B ↦ α.1) (biprod.inr_snd (X := A) (Y := B))) (op ⊤)) t₂
      change (biprod.snd : A ⊞ B ⟶ B).1.app (op ⊤) ((biprod.inl : A ⟶ A ⊞ B).1.app (op ⊤) t₁) = 0 at h1
      change (biprod.snd : A ⊞ B ⟶ B).1.app (op ⊤) ((biprod.inr : B ⟶ A ⊞ B).1.app (op ⊤) t₂) = t₂ at h2
      rw [h1, h2, zero_add]
    rw [hnS, hnSs, hst]
    have hcomp2 : B.1.map (homOfLE (le_top : W ≤ ⊤)).op t₂ =
        B.1.map (homOfLE (inf_le_right : W ≤ W₂)).op (B.1.map (homOfLE (le_top : W₂ ≤ ⊤)).op t₂) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [hcomp2, ht₂, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

/-- Scalar-linear cohomology vanishing for an `R`-module sheaf whose underlying abelian sheaf is
compact-soft on a compact Hausdorff space `X` (valid in every characteristic via
`FlasqueCohomology.cohomologyComparison`). -/
theorem subsingleton_moduleH_of_forgottenIsSoft [CompactSpace X] [T2Space X]
    {R : Type u} [CommRing R] (F : X.Sheaf (ModuleCat.{u} R))
    (hF : IsSoft ((forgetScalars X R).obj F)) (n : ℕ) :
    Subsingleton (moduleH F (n + 1)) :=
  have := isSoft_acyclic ((forgetScalars X R).obj F) hF n
  (cohomologyComparison F (n + 1)).toEquiv.subsingleton

private def softCycleSequence (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) (i j : ℤ) :
    ShortComplex (X.Sheaf AddCommGrpCat.{u}) :=
  ShortComplex.mk (kernel.ι (K.d i j))
    (kernel.lift (K.d j (j + 1)) (K.d i j) (K.d_comp_d _ _ _))
    (by simp [← cancel_mono (kernel.ι (K.d j (j + 1)))])

private theorem softCycleSequence_shortExact (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ)
    (i j : ℤ) (hij : i + 1 = j) (hex : K.ExactAt j) : (softCycleSequence K i j).ShortExact := by
  have hs : (K.sc' i j (j + 1)).Exact :=
    (K.exactAt_iff' _ _ _ (by simp; omega) (by simp)).mp hex
  have : Epi (softCycleSequence K i j).g := hs.epi_kernelLift
  have : Mono (softCycleSequence K i j).f := inferInstanceAs (Mono (kernel.ι (K.d i j)))
  refine { exact := ?_ }
  apply ShortComplex.exact_of_f_is_kernel
  apply KernelFork.IsLimit.ofι'
  intro A k hk
  change A ⟶ K.X i at k
  let g := kernel.lift (K.d j (j + 1)) (K.d i j) (K.d_comp_d _ _ _)
  change k ≫ g = 0 at hk
  have h : k ≫ K.d i j = 0 := calc
    _ = (k ≫ g) ≫ kernel.ι (K.d j (j + 1)) := by
      rw [Category.assoc, show g ≫ kernel.ι _ = K.d i j from kernel.lift_ι _ _ _]
    _ = 0 := by rw [hk, zero_comp]
  exact ⟨kernel.lift _ k h, kernel.lift_ι _ _ _⟩

private theorem cycle_isSoft [CompactSpace X] [T2Space X]
    (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) (b : ℤ) [K.IsStrictlyGE b]
    (hex : ∀ i, K.ExactAt i) (hsoft : ∀ i, IsSoft (K.X i)) (i : ℤ) :
    IsSoft (kernel (K.d i (i + 1))) := by
  have hb (j : ℤ) (hj : j ≤ b) : IsSoft (kernel (K.d j (j + 1))) := by
    let S := softCycleSequence K (j - 1) j
    have hs : S.ShortExact := softCycleSequence_shortExact _ _ _ (by omega) (hex _)
    have : Epi S.g := hs.epi_g
    have hzero₂ : IsZero S.X₂ := K.isZero_of_isStrictlyGE b _ (by omega)
    have : IsZero S.X₃ := IsZero.of_epi S.g hzero₂
    exact isSoft_of_isZero S.X₃ this
  by_cases hi : i ≤ b
  · exact hb i hi
  have hn : i = b + (i - b).toNat := by omega
  rw [hn]
  generalize (i - b).toNat = n
  induction n with
  | zero =>
    rw [show b + (↑(0 : ℕ) : ℤ) = b by omega]
    exact hb b le_rfl
  | succ n ih =>
    let S := softCycleSequence K (b + n) (b + n + 1)
    have h1 : IsSoft S.X₁ := ih
    have h2 : IsSoft S.X₂ := hsoft _
    have hs := isSoft_of_shortExact_of_isSoft₁₂
      (softCycleSequence_shortExact K (b + n) (b + n + 1) rfl (hex _)) h1 h2
    rw [show b + (↑(n + 1) : ℤ) = b + ↑n + 1 by omega]
    exact hs

local instance abelianGlobalSections_additive (X : TopCat.{u}) :
    (abelianGlobalSections X).Additive :=
  inferInstanceAs (Functor.Additive
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (⊤ : Opens X))))

/-- Evaluating a bounded-below exact cochain complex of compact-soft abelian sheaves on global
sections over a compact Hausdorff space `X` yields an exact cochain complex. -/
theorem exactAt_globalSections_of_isSoft [CompactSpace X] [T2Space X]
    (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) (b : ℤ) [K.IsStrictlyGE b]
    (hex : ∀ i, K.ExactAt i) (hsoft : ∀ i, IsSoft (K.X i)) (i : ℤ) :
    (((abelianGlobalSections X).mapHomologicalComplex (.up ℤ)).obj K).ExactAt i := by
  let F := abelianGlobalSections X
  let S := softCycleSequence K (i - 1) i
  have h1 : IsSoft S.X₁ := by
    have h := cycle_isSoft K b hex hsoft (i - 1)
    rwa [show i - 1 + 1 = i by omega] at h
  have hE : Epi (F.map S.g) :=
    isSoft_epi_of_shortExact (softCycleSequence_shortExact _ _ _ (by omega) (hex _)) h1
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  rw [L.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp), ShortComplex.exact_iff_epi_kernel_lift]
  let g := kernel.lift (K.d i (i + 1)) (K.d (i - 1) i) (K.d_comp_d _ _ _)
  have hcomp : F.map g ≫ kernelComparison (K.d i (i + 1)) F =
      kernel.lift (L.d i (i + 1)) (L.d (i - 1) i) (L.d_comp_d _ _ _) := by
    rw [← cancel_mono (kernel.ι (L.d i (i + 1)))]
    simp [L, g]
  change Epi (kernel.lift (L.d i (i + 1)) (L.d (i - 1) i) _)
  rw [← hcomp]
  have : Epi (F.map g) := hE
  have : PreservesLimits F := inferInstanceAs (PreservesLimits
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (⊤ : Opens X))))
  have : IsIso (kernelComparison (K.d i (i + 1)) F) :=
    inferInstanceAs (IsIso (PreservesKernel.iso F (K.d i (i + 1))).hom)
  infer_instance

/-- For any morphism `φ : K ⟶ L` in `CochainComplex C ℤ`, `QuasiIso φ` holds iff
`CochainComplex.mappingCone φ` is exact in every degree. -/
theorem quasiIso_iff_exactAt_mappingCone {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ ∀ i : ℤ, (CochainComplex.mappingCone φ).ExactAt i := by
  let H₀ := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let T := CochainComplex.mappingCone.triangleh φ
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished φ
  have hqIso : QuasiIso φ ↔ ∀ n : ℤ, IsIso ((H₀.shift n).map T.mor₁) := by
    rw [quasiIso_iff]
    refine forall_congr' fun n ↦ ?_
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n) φ).symm
  have hexIso : (∀ n : ℤ, (CochainComplex.mappingCone φ).ExactAt n) ↔
      ∀ n : ℤ, IsZero ((H₀.shift n).obj T.obj₃) := by
    refine forall_congr' fun n ↦ ?_
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ⟨fun h ↦ h.of_iso ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app _),
      fun h ↦ h.of_iso ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app _).symm⟩
  rw [hqIso, hexIso]
  have h₁ := fun n ↦ (H₀.homologySequence_exact₃ T hT n _ rfl).isZero_X₂_iff
  have h₂ := fun n ↦ H₀.homologySequence_mono_shift_map_mor₁_iff T hT n _ rfl
  have h₃ := fun n ↦ H₀.homologySequence_epi_shift_map_mor₁_iff T hT n
  simp only [h₁, ← h₂, ← h₃]
  constructor
  · intro h n
    have := h n
    have := h (n + 1)
    exact ⟨inferInstance, inferInstance⟩
  · intro h n
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
    have : Epi ((H₀.shift (m + 1)).map T.mor₁) := (h (m + 1)).1
    have : Mono ((H₀.shift (m + 1)).map T.mor₁) := (h m).2
    exact isIso_of_mono_of_epi _

/-- A quasi-isomorphism between bounded-below cochain complexes of compact-soft abelian sheaves on
a compact Hausdorff space `X` induces a quasi-isomorphism on global sections. -/
theorem quasiIso_globalSections_of_isSoft [CompactSpace X] [T2Space X]
    {K L : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ} (b : ℤ)
    [K.IsStrictlyGE b] [L.IsStrictlyGE b]
    (hK : ∀ i, IsSoft (K.X i)) (hL : ∀ i, IsSoft (L.X i))
    (φ : K ⟶ L) (hφ : QuasiIso φ) :
    QuasiIso (((abelianGlobalSections X).mapHomologicalComplex (.up ℤ)).map φ) := by
  let F := abelianGlobalSections X
  have hConeExact : ∀ i : ℤ, (CochainComplex.mappingCone φ).ExactAt i :=
    (quasiIso_iff_exactAt_mappingCone φ).mp hφ
  have hConeGE : (CochainComplex.mappingCone φ).IsStrictlyGE (b - 1) :=
    CochainComplex.isStrictlyGE_mappingCone φ b b (b - 1) (by omega) (by omega)
  have hConeSoft : ∀ i : ℤ, IsSoft ((CochainComplex.mappingCone φ).X i) := fun i ↦ by
    have e := HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) (by simp)
    exact isSoft_of_iso e (isSoft_biprod (hK (i + 1)) (hL i))
  rw [quasiIso_iff_exactAt_mappingCone]
  intro i
  have hExactF := exactAt_globalSections_of_isSoft (CochainComplex.mappingCone φ) (b - 1)
    hConeExact hConeSoft i
  have eCone : (F.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.mappingCone φ) ≅
      CochainComplex.mappingCone ((F.mapHomologicalComplex (.up ℤ)).map φ) :=
    HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso φ F
  exact (ShortComplex.exact_iff_of_iso
    ((HomologicalComplex.shortComplexFunctor _ _ i).mapIso eCone)).mp hExactF

/-- Naturality of `HomologicalComplex.extend` along any additive functor `F`. -/
private def mapExtendNatIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).extend ComplexShape.embeddingUpNat := by
  let e := ComplexShape.embeddingUpNat
  refine HomologicalComplex.Hom.isoOfComponents (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · cases i with
    | ofNat n =>
      exact F.mapIso (K.extendXIso e (i := n) (i' := Int.ofNat n) rfl) ≪≫
        (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso e (i := n) (i' := Int.ofNat n) rfl).symm
    | negSucc m =>
      have h1 : IsZero (F.obj ((K.extend e).X (Int.negSucc m))) :=
        F.map_isZero (K.isZero_extend_X e (Int.negSucc m) (fun n h ↦ by simp [e] at h))
      have h2 : IsZero ((((F.mapHomologicalComplex (.up ℕ)).obj K).extend e).X (Int.negSucc m)) :=
        ((F.mapHomologicalComplex (.up ℕ)).obj K).isZero_extend_X e (Int.negSucc m)
          (fun n h ↦ by simp [e] at h)
      exact h1.iso h2
  · simp only [ComplexShape.up_Rel] at hij
    cases i with
    | negSucc m =>
      apply Limits.IsZero.eq_of_src
      exact F.map_isZero (K.isZero_extend_X e (Int.negSucc m) (fun n h ↦ by simp [e] at h))
    | ofNat n =>
      cases j with
      | negSucc m => simp only [Int.ofNat_eq_natCast] at hij; omega
      | ofNat m =>
        simp only [Int.ofNat_eq_natCast] at hij
        have hm : m = n + 1 := by omega
        subst hm
        dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
        have hL := K.extend_d_eq e (i := n) (j := n + 1) (i' := Int.ofNat n)
          (j' := Int.ofNat (n + 1)) rfl rfl
        have hR := ((F.mapHomologicalComplex (.up ℕ)).obj K).extend_d_eq e (i := n) (j := n + 1)
          (i' := Int.ofNat n) (j' := Int.ofNat (n + 1)) rfl rfl
        change (F.map (K.extendXIso e (i := n) (i' := Int.ofNat n) rfl).hom ≫
              (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso e
                (i := n) (i' := Int.ofNat n) rfl).inv) ≫
            (((F.mapHomologicalComplex (.up ℕ)).obj K).extend e).d (Int.ofNat n) (Int.ofNat (n + 1)) =
          F.map ((K.extend e).d (Int.ofNat n) (Int.ofNat (n + 1))) ≫
            (F.map (K.extendXIso e (i := n + 1) (i' := Int.ofNat (n + 1)) rfl).hom ≫
              (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso e
                (i := n + 1) (i' := Int.ofNat (n + 1)) rfl).inv)
        rw [hL, hR]
        simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
          Functor.mapHomologicalComplex_obj_d]
        have hinv : F.map (K.extendXIso e (i := n + 1) (i' := Int.ofNat (n + 1)) rfl).inv ≫
            F.map (K.extendXIso e (i := n + 1) (i' := Int.ofNat (n + 1)) rfl).hom = 𝟙 _ :=
          (F.mapIso (K.extendXIso e (i := n + 1) (i' := Int.ofNat (n + 1)) rfl)).inv_hom_id
        rw [reassoc_of% hinv]

/-- `ℕ`-indexed version of `quasiIso_globalSections_of_isSoft`. -/
theorem quasiIso_globalSections_of_isSoft_nat [CompactSpace X] [T2Space X]
    {K L : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℕ}
    (hK : ∀ n, IsSoft (K.X n)) (hL : ∀ n, IsSoft (L.X n))
    (φ : K ⟶ L) (hφ : QuasiIso φ) :
    QuasiIso (((abelianGlobalSections X).mapHomologicalComplex (.up ℕ)).map φ) := by
  let e := ComplexShape.embeddingUpNat
  let F := abelianGlobalSections X
  let K' := K.extend e
  let L' := L.extend e
  let φ' : K' ⟶ L' := HomologicalComplex.extendMap φ e
  have hK'GE : CochainComplex.IsStrictlyGE K' 0 := by
    constructor
    intro i hi
    have hnot : ∀ n : ℕ, e.f n ≠ i := by
      intro n hn
      exact hi n (by
        change (0 : ℤ) + (n : ℤ) = i
        rw [zero_add]
        exact hn)
    exact K.isZero_extend_X e i hnot
  have hL'GE : CochainComplex.IsStrictlyGE L' 0 := by
    constructor
    intro i hi
    have hnot : ∀ n : ℕ, e.f n ≠ i := by
      intro n hn
      exact hi n (by
        change (0 : ℤ) + (n : ℤ) = i
        rw [zero_add]
        exact hn)
    exact L.isZero_extend_X e i hnot
  have hK'Soft : ∀ i : ℤ, IsSoft (K'.X i) := fun i ↦ by
    cases i with
    | ofNat n =>
      exact isSoft_of_iso (K.extendXIso e (i := n) (i' := Int.ofNat n) rfl) (hK n)
    | negSucc m =>
      exact isSoft_of_isZero _ (K.isZero_extend_X e (Int.negSucc m) (fun n h ↦ by simp [e] at h))
  have hL'Soft : ∀ i : ℤ, IsSoft (L'.X i) := fun i ↦ by
    cases i with
    | ofNat n =>
      exact isSoft_of_iso (L.extendXIso e (i := n) (i' := Int.ofNat n) rfl) (hL n)
    | negSucc m =>
      exact isSoft_of_isZero _ (L.isZero_extend_X e (Int.negSucc m) (fun n h ↦ by simp [e] at h))
  have hφ' : QuasiIso φ' := by
    rw [quasiIso_iff]
    intro i
    cases i with
    | ofNat n =>
      exact (HomologicalComplex.quasiIsoAt_extendMap_iff φ e (rfl : e.f n = Int.ofNat n)).2
        ((quasiIso_iff φ).1 hφ n)
    | negSucc m =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have hK0 : IsZero (K'.homology (Int.negSucc m)) :=
        (HomologicalComplex.ExactAt.of_isZero
          (K.isZero_extend_X e (Int.negSucc m) (fun n h ↦ by simp [e] at h))).isZero_homology
      have hL0 : IsZero (L'.homology (Int.negSucc m)) :=
        (HomologicalComplex.ExactAt.of_isZero
          (L.isZero_extend_X e (Int.negSucc m) (fun n h ↦ by simp [e] at h))).isZero_homology
      exact ⟨⟨0, hK0.eq_of_src _ _, hL0.eq_of_src _ _⟩⟩
  have hFq' : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map φ') :=
    quasiIso_globalSections_of_isSoft 0 hK'Soft hL'Soft φ' hφ'
  rw [quasiIso_iff]
  intro n
  have hnat : (F.mapHomologicalComplex (.up ℤ)).map φ' ≫ (mapExtendNatIso F L).hom =
      (mapExtendNatIso F K).hom ≫
        HomologicalComplex.extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ) e := by
    apply HomologicalComplex.hom_ext
    intro i
    cases i with
    | negSucc m =>
      apply Limits.IsZero.eq_of_src
      exact F.map_isZero (K.isZero_extend_X e (Int.negSucc m) (fun r h ↦ by simp [e] at h))
    | ofNat r =>
      dsimp only [mapExtendNatIso, HomologicalComplex.Hom.isoOfComponents, Iso.trans_hom,
        Functor.mapIso_hom, Iso.symm_hom, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
        φ', e]
      have h1 := HomologicalComplex.extendMap_f φ ComplexShape.embeddingUpNat
        (i := r) (i' := Int.ofNat r) rfl
      have h2 := HomologicalComplex.extendMap_f ((F.mapHomologicalComplex (.up ℕ)).map φ)
        ComplexShape.embeddingUpNat (i := r) (i' := Int.ofNat r) rfl
      erw [h1, h2]
      simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Functor.mapHomologicalComplex_map_f]
      have hinv : F.map (L.extendXIso ComplexShape.embeddingUpNat (i := r) (i' := Int.ofNat r) rfl).inv ≫
          F.map (L.extendXIso ComplexShape.embeddingUpNat (i := r) (i' := Int.ofNat r) rfl).hom = 𝟙 _ :=
        (F.mapIso (L.extendXIso ComplexShape.embeddingUpNat (i := r) (i' := Int.ofNat r) rfl)).inv_hom_id
      rw [reassoc_of% hinv]
  have hExtQis : QuasiIsoAt (HomologicalComplex.extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ) e)
      (Int.ofNat n) := by
    have hcomp : QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map φ' ≫ (mapExtendNatIso F L).hom)
        (Int.ofNat n) := inferInstance
    rw [hnat] at hcomp
    exact quasiIsoAt_of_comp_left (mapExtendNatIso F K).hom _ (Int.ofNat n)
  exact (HomologicalComplex.quasiIsoAt_extendMap_iff
    ((F.mapHomologicalComplex (.up ℕ)).map φ) e (rfl : e.f n = Int.ofNat n)).1 hExtQis

/-- For `R`-module sheaves on a compact Hausdorff space `X`, any quasi-isomorphism `φ : K ⟶ L` in
`CochainComplex (X.Sheaf (ModuleCat.{u} R)) ℕ` whose terms are compact-soft after
`forgetScalars X R` induces a quasi-isomorphism on `ringModuleGlobalSections X R`. -/
theorem quasiIso_ringModuleGlobalSections_of_forgottenIsSoft_nat [CompactSpace X] [T2Space X]
    {R : Type u} [CommRing R]
    {K L : CochainComplex (X.Sheaf (ModuleCat.{u} R)) ℕ}
    (hK : ∀ n, IsSoft ((forgetScalars X R).obj (K.X n)))
    (hL : ∀ n, IsSoft ((forgetScalars X R).obj (L.X n)))
    (φ : K ⟶ L) (hφ : QuasiIso φ) :
    QuasiIso (((ringModuleGlobalSections X R).mapHomologicalComplex (.up ℕ)).map φ) := by
  let U := underlyingAdditive R
  let F := forgetScalars X R
  have hFφ : QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map φ) := inferInstance
  have hAb : QuasiIso (((abelianGlobalSections X).mapHomologicalComplex (.up ℕ)).map
      ((F.mapHomologicalComplex (.up ℕ)).map φ)) :=
    quasiIso_globalSections_of_isSoft_nat hK hL _ hFφ
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let ψ := ((ringModuleGlobalSections X R).mapHomologicalComplex (.up ℕ)).map φ
  let scψ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (.up ℕ) n).map ψ
  have h1 : IsIso (ShortComplex.homologyMap (U.mapShortComplex.map scψ)) := by
    have hq : QuasiIsoAt (((abelianGlobalSections X).mapHomologicalComplex (.up ℕ)).map
        ((F.mapHomologicalComplex (.up ℕ)).map φ)) n := inferInstance
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 hq
  have hU : IsIso (U.map (ShortComplex.homologyMap scψ)) := by
    have hnat := ShortComplex.mapHomologyIso_hom_naturality scψ U
    have : IsIso (ShortComplex.homologyMap (U.mapShortComplex.map scψ) ≫
        (_root_.CategoryTheory.ShortComplex.mapHomologyIso _ U).hom) := by
      have := h1; infer_instance
    rw [hnat] at this
    exact IsIso.of_isIso_comp_left (_root_.CategoryTheory.ShortComplex.mapHomologyIso _ U).hom _
  exact isIso_of_reflects_iso (ShortComplex.homologyMap scψ) U

end SoftComplexAcyclicity

/-! ### Section 4: Filtered Union `colim_a K_{U_a} ≅ K_V` and Borel–Moore Cochain Comparison -/

section FilteredBorelMooreCochains

variable {X : TopCat.{u}}

private local instance sheafHasColimitsOfShape (R : Type u) [CommRing R]
    (J : Type u) [SmallCategory J] : HasColimitsOfShape J (X.Sheaf (ModuleCat.{u} R)) :=
  inferInstanceAs (HasColimitsOfShape J
    (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))

private local instance cochainSheafHasColimitsOfShape (R : Type u) [CommRing R]
    (J : Type u) [SmallCategory J] :
    HasColimitsOfShape J (CochainComplex (X.Sheaf (ModuleCat.{u} R)) ℕ) :=
  inferInstance

/-- Evaluation at `x ∈ W` identifies the stalk of `OpenExtensionByZero.sheaf R W` at `x` with `R`. -/
def openExtensionStalkIso_mem (R : Type u) [CommRing R] (W : Opens X) {x : X} (hxW : x ∈ W) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj
      (OpenExtensionByZero.sheaf (X := X) R W).1 ≅ ModuleCat.of R R := by
  let F := OpenExtensionByZero.sheaf (X := X) R W
  let coc : Cocone ((OpenNhds.inclusion x).op ⋙ F.1) :=
    Cocone.mk (ModuleCat.of R R)
      { app U := ModuleCat.ofHom
          { toFun s := s.val ⟨x, U.unop.2⟩
            map_add' _ _ := rfl
            map_smul' _ _ := rfl }
        naturality _ _ _ := by ext s; rfl }
  let hom : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj F.1 ⟶ ModuleCat.of R R :=
    colimit.desc ((OpenNhds.inclusion x).op ⋙ F.1) coc
  let unitW : F.1.obj (op W) := OpenExtensionByZero.unitSection R W
  let inv : ModuleCat.of R R ⟶ (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj F.1 :=
    ModuleCat.ofHom
      { toFun r := TopCat.Presheaf.germ F.1 W x hxW (r • unitW)
        map_add' r s := by
          rw [add_smul, map_add]
          rfl
        map_smul' c r := by
          change TopCat.Presheaf.germ F.1 W x hxW ((c * r) • unitW) =
            c • TopCat.Presheaf.germ F.1 W x hxW (r • unitW)
          rw [mul_smul, map_smul] }
  refine ⟨hom, inv, ?_, ?_⟩
  · apply TopCat.Presheaf.stalk_hom_ext
    intro U hxU
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    have h1 : hom (TopCat.Presheaf.germ F.1 U x hxU s) = s.val ⟨x, hxU⟩ :=
      ConcreteCategory.congr_hom (colimit.ι_desc coc (op ⟨U, hxU⟩)) s
    change inv (hom (TopCat.Presheaf.germ F.1 U x hxU s)) = TopCat.Presheaf.germ F.1 U x hxU s
    rw [h1]
    obtain ⟨O, hOopen, hxO, hconst⟩ := s.property.1 ⟨x, hxU⟩
    let V : Opens X := ⟨(U.1 ∩ W.1) ∩ O, (U.2.inter W.2).inter hOopen⟩
    have hxV : x ∈ V := ⟨⟨hxU, hxW⟩, hxO⟩
    have hVW : V ≤ W := fun _ hy ↦ hy.1.2
    have hVU : V ≤ U := fun _ hy ↦ hy.1.1
    change TopCat.Presheaf.germ F.1 W x hxW (s.val ⟨x, hxU⟩ • unitW) =
      TopCat.Presheaf.germ F.1 U x hxU s
    rw [← TopCat.Presheaf.germ_res_apply F.1 (homOfLE hVW) x hxV,
      ← TopCat.Presheaf.germ_res_apply F.1 (homOfLE hVU) x hxV]
    congr 1
    apply Subtype.ext
    funext y
    change s.val ⟨x, hxU⟩ * 1 = s.val ⟨y.1, hVU y.2⟩
    rw [mul_one]
    exact (hconst ⟨y.1, hVU y.2⟩ y.2.2).symm
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    have h : hom (TopCat.Presheaf.germ F.1 W x hxW (r • unitW)) = (r • unitW).val ⟨x, hxW⟩ :=
      ConcreteCategory.congr_hom (colimit.ι_desc coc (op ⟨W, hxW⟩)) (r • unitW)
    change hom (TopCat.Presheaf.germ F.1 W x hxW (r • unitW)) = r
    rw [h]
    change r * 1 = r
    exact mul_one r

theorem openExtensionStalkIso_mem_hom_germ (R : Type u) [CommRing R] (W : Opens X)
    {x : X} (hxW : x ∈ W) (U : Opens X) (hxU : x ∈ U)
    (s : (OpenExtensionByZero.sheaf (X := X) R W).1.obj (op U)) :
    (openExtensionStalkIso_mem R W hxW).hom
      (TopCat.Presheaf.germ (OpenExtensionByZero.sheaf (X := X) R W).1 U x hxU s) =
      s.val ⟨x, hxU⟩ := by
  let F := OpenExtensionByZero.sheaf (X := X) R W
  let coc : Cocone ((OpenNhds.inclusion x).op ⋙ F.1) :=
    Cocone.mk (ModuleCat.of R R)
      { app V := ModuleCat.ofHom
          { toFun t := t.val ⟨x, V.unop.2⟩
            map_add' _ _ := rfl
            map_smul' _ _ := rfl }
        naturality _ _ _ := by ext t; rfl }
  change (colimit.desc ((OpenNhds.inclusion x).op ⋙ F.1) coc)
    (TopCat.Presheaf.germ F.1 U x hxU s) = s.val ⟨x, hxU⟩
  exact ConcreteCategory.congr_hom (colimit.ι_desc coc (op ⟨U, hxU⟩)) s

/-- Outside `W`, the stalk of `OpenExtensionByZero.sheaf R W` vanishes (`Subsingleton`). -/
theorem subsingleton_openExtensionStalk_notMem (R : Type u) [CommRing R] (W : Opens X)
    {x : X} (hxW : x ∉ W) :
    Subsingleton ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj
      (OpenExtensionByZero.sheaf (X := X) R W).1) := by
  let F := OpenExtensionByZero.sheaf (X := X) R W
  apply _root_.subsingleton_of_forall_eq 0
  intro ξ
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F := F.1) (x := x) ξ
  obtain ⟨O, hOopen, hxO, hconst⟩ := s.property.1 ⟨x, hxU⟩
  let V : Opens X := ⟨U.1 ∩ O, U.2.inter hOopen⟩
  have hxV : x ∈ V := ⟨hxU, hxO⟩
  have hVU : V ≤ U := Set.inter_subset_left
  rw [← TopCat.Presheaf.germ_res_apply F.1 (homOfLE hVU) x hxV s]
  have hsV0 : F.1.map (homOfLE hVU).op s = 0 := by
    apply Subtype.ext
    funext y
    change s.val ⟨y.1, y.2.1⟩ = 0
    rw [hconst ⟨y.1, y.2.1⟩ y.2.2]
    exact s.property.2 ⟨x, hxU⟩ hxW
  rw [hsV0, map_zero]
  rfl

/-- Cocone `j ↦ K_{U_j} ⟶ K_V` for a diagram `U : J ⥤ Opens X` with union `V`. -/
def openExtensionCocone {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    Cocone (U ⋙ openExtensionByZeroFunctor X k) where
  pt := OpenExtensionByZero.sheaf (X := X) k V
  ι :=
    { app j := OpenExtensionByZero.supportInclusion (X := X) k (hUV ▸ le_iSup U.obj j)
      naturality _ _ _ := by
        apply ObjectProperty.hom_ext
        apply TopCat.Presheaf.ext
        intro W
        apply ModuleCat.hom_ext
        ext s
        rfl }

/-- For a filtered diagram of opens `U : J ⥤ Opens X` with union `⨆ j, U.obj j = V`, the canonical
cocone exhibits `K_V` as the colimit `colim_j K_{U_j}` in `X.Sheaf (ModuleCat.{u} k)`. -/
def isColimit_openExtensionCocone {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    IsColimit (openExtensionCocone (X := X) (k := k) U V hUV) := by
  classical
  let D := U ⋙ openExtensionByZeroFunctor X k
  let c := openExtensionCocone (X := X) (k := k) U V hUV
  suffices IsIso ((colimit.isColimit D).desc c) from IsColimit.ofPointIso (colimit.isColimit D)
  let φ : colimit D ⟶ c.pt := (colimit.isColimit D).desc c
  have hF : IsIso ((forgetScalars X k).map φ) := by
    have hstalkAll : ∀ x : X,
        IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((forgetScalars X k).map φ).1) := by
      intro x
      let SMod := TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x
      have hstalkModCol : IsColimit (SMod.mapCocone (colimit.cocone D)) := by
        have : SMod.IsLeftAdjoint :=
          (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).isLeftAdjoint
        exact isColimitOfPreserves SMod (colimit.isColimit D)
      have hbijMod : Function.Bijective (SMod.map φ).hom := by
        have hcolT : IsColimit ((SMod ⋙ forget (ModuleCat.{u} k)).mapCocone (colimit.cocone D)) :=
          isColimitOfPreserves (forget (ModuleCat.{u} k)) hstalkModCol
        by_cases hxV : x ∈ V
        · have hxSup : x ∈ iSup U.obj := hUV.symm ▸ hxV
          obtain ⟨j₀, hj₀⟩ := Opens.mem_iSup.mp hxSup
          have hcomp : ∀ (j : J) (hj : x ∈ U.obj j) (ξ : SMod.obj (D.obj j)),
              (openExtensionStalkIso_mem k V hxV).hom ((SMod.map (c.ι.app j)).hom ξ) =
                (openExtensionStalkIso_mem k (U.obj j) hj).hom ξ := by
            intro j hj ξ
            obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F := (D.obj j).1) (x := x) ξ
            change (openExtensionStalkIso_mem k V hxV).hom
                ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map (c.ι.app j).1
                  (TopCat.Presheaf.germ (D.obj j).1 W x hxW s)) = _
            rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
            change (openExtensionStalkIso_mem k V hxV).hom
                (TopCat.Presheaf.germ (OpenExtensionByZero.sheaf (X := X) k V).1 W x hxW
                  ((c.ι.app j).1.app (op W) s)) = _
            dsimp only [c, openExtensionCocone, D]
            erw [openExtensionStalkIso_mem_hom_germ, openExtensionStalkIso_mem_hom_germ]
            rfl
          constructor
          · intro a b hab
            obtain ⟨j₁, ξ₁, rfl⟩ := Types.jointly_surjective_of_isColimit hcolT a
            obtain ⟨j₂, ξ₂, rfl⟩ := Types.jointly_surjective_of_isColimit hcolT b
            obtain ⟨k₁, g, _⟩ := exists_filtered_upper_bound ![j₀, j₁, j₂]
            let u₀ : j₀ ⟶ k₁ := g 0
            let u₁ : j₁ ⟶ k₁ := g 1
            let u₂ : j₂ ⟶ k₁ := g 2
            have hxk₁ : x ∈ U.obj k₁ := leOfHom (U.map u₀) hj₀
            let ξ₁' := (SMod.map (D.map u₁)).hom ξ₁
            let ξ₂' := (SMod.map (D.map u₂)).hom ξ₂
            have ha' : (SMod.map (colimit.ι D j₁)).hom ξ₁ = (SMod.map (colimit.ι D k₁)).hom ξ₁' := by
              have hw : SMod.map (D.map u₁) ≫ SMod.map (colimit.ι D k₁) = SMod.map (colimit.ι D j₁) := by
                rw [← SMod.map_comp, colimit.w]
              exact (ConcreteCategory.congr_hom hw ξ₁).symm
            have hb' : (SMod.map (colimit.ι D j₂)).hom ξ₂ = (SMod.map (colimit.ι D k₁)).hom ξ₂' := by
              have hw : SMod.map (D.map u₂) ≫ SMod.map (colimit.ι D k₁) = SMod.map (colimit.ι D j₂) := by
                rw [← SMod.map_comp, colimit.w]
              exact (ConcreteCategory.congr_hom hw ξ₂).symm
            change (SMod.map φ).hom ((SMod.map (colimit.ι D j₁)).hom ξ₁) =
              (SMod.map φ).hom ((SMod.map (colimit.ι D j₂)).hom ξ₂) at hab
            change (SMod.map (colimit.ι D j₁)).hom ξ₁ = (SMod.map (colimit.ι D j₂)).hom ξ₂
            rw [ha', hb'] at hab ⊢
            have hφk : ∀ ξ, (SMod.map φ).hom ((SMod.map (colimit.ι D k₁)).hom ξ) =
                (SMod.map (c.ι.app k₁)).hom ξ := fun ξ ↦ by
              have h : SMod.map (colimit.ι D k₁) ≫ SMod.map φ = SMod.map (c.ι.app k₁) := by
                rw [← SMod.map_comp]
                exact congrArg SMod.map ((colimit.isColimit D).fac c k₁)
              exact ConcreteCategory.congr_hom h ξ
            rw [hφk ξ₁', hφk ξ₂'] at hab
            have heval := congrArg (openExtensionStalkIso_mem k V hxV).hom hab
            rw [hcomp k₁ hxk₁ ξ₁', hcomp k₁ hxk₁ ξ₂'] at heval
            have hξeq : ξ₁' = ξ₂' :=
              (ConcreteCategory.bijective_of_isIso (openExtensionStalkIso_mem k (U.obj k₁) hxk₁).hom).1 heval
            rw [hξeq]
          · intro y
            let r : k := (openExtensionStalkIso_mem k V hxV).hom y
            let ξ : SMod.obj (D.obj j₀) := (openExtensionStalkIso_mem k (U.obj j₀) hj₀).inv r
            refine ⟨(SMod.map (colimit.ι D j₀)).hom ξ, ?_⟩
            apply (ConcreteCategory.bijective_of_isIso (openExtensionStalkIso_mem k V hxV).hom).1
            have hφj : (SMod.map φ).hom ((SMod.map (colimit.ι D j₀)).hom ξ) =
                (SMod.map (c.ι.app j₀)).hom ξ := by
              have h : SMod.map (colimit.ι D j₀) ≫ SMod.map φ = SMod.map (c.ι.app j₀) := by
                rw [← SMod.map_comp]
                exact congrArg SMod.map ((colimit.isColimit D).fac c j₀)
              exact ConcreteCategory.congr_hom h ξ
            rw [hφj, hcomp j₀ hj₀ ξ]
            exact ConcreteCategory.congr_hom (openExtensionStalkIso_mem k (U.obj j₀) hj₀).inv_hom_id r
        · have hsubV : Subsingleton (SMod.obj c.pt) := subsingleton_openExtensionStalk_notMem k V hxV
          have hsubCol : Subsingleton (SMod.obj (colimit D)) := by
            apply _root_.subsingleton_of_forall_eq 0
            intro a
            obtain ⟨j, ξ, rfl⟩ := Types.jointly_surjective_of_isColimit hcolT a
            have hxj : x ∉ U.obj j := fun h ↦ hxV (hUV ▸ Opens.mem_iSup.mpr ⟨j, h⟩)
            have hsubJ : Subsingleton (SMod.obj (D.obj j)) :=
              subsingleton_openExtensionStalk_notMem k (U.obj j) hxj
            change (SMod.map (colimit.ι D j)).hom ξ = 0
            rw [@Subsingleton.elim _ hsubJ ξ 0, map_zero]
          exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
      have hIsoMod : IsIso (SMod.map φ) :=
        (ConcreteCategory.isIso_iff_bijective (SMod.map φ)).mpr hbijMod
      let eStalk : ∀ G : X.Sheaf (ModuleCat.{u} k),
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj ((forgetScalars X k).obj G).1 ≅
            (underlyingAdditive k).obj (SMod.obj G) := fun G ↦
        (preservesColimitIso (underlyingAdditive k) ((OpenNhds.inclusion x).op ⋙ G.1)).symm
      have hnat : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((forgetScalars X k).map φ).1 ≫
          (eStalk c.pt).hom = (eStalk (colimit D)).hom ≫ (underlyingAdditive k).map (SMod.map φ) := by
        apply colimit.hom_ext
        intro W
        have h1 : colimit.ι (((OpenNhds.inclusion x).op ⋙ (colimit D).1) ⋙ underlyingAdditive k) W ≫
            (eStalk (colimit D)).hom =
            (underlyingAdditive k).map (colimit.ι ((OpenNhds.inclusion x).op ⋙ (colimit D).1) W) :=
          ι_preservesColimitIso_inv (underlyingAdditive k) ((OpenNhds.inclusion x).op ⋙ (colimit D).1) W
        have h2 : colimit.ι (((OpenNhds.inclusion x).op ⋙ c.pt.1) ⋙ underlyingAdditive k) W ≫
            (eStalk c.pt).hom =
            (underlyingAdditive k).map (colimit.ι ((OpenNhds.inclusion x).op ⋙ c.pt.1) W) :=
          ι_preservesColimitIso_inv (underlyingAdditive k) ((OpenNhds.inclusion x).op ⋙ c.pt.1) W
        have hL : colimit.ι (((OpenNhds.inclusion x).op ⋙ (colimit D).1) ⋙ underlyingAdditive k) W ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((forgetScalars X k).map φ).1 ≫
            (eStalk c.pt).hom =
            (underlyingAdditive k).map (φ.1.app (op ((OpenNhds.inclusion x).obj W.unop))) ≫
              (underlyingAdditive k).map (colimit.ι ((OpenNhds.inclusion x).op ⋙ c.pt.1) W) := by
          erw [colimit.ι_map_assoc]
          exact congrArg ((underlyingAdditive k).map (φ.1.app (op ((OpenNhds.inclusion x).obj W.unop))) ≫ ·) h2
        have hR : colimit.ι (((OpenNhds.inclusion x).op ⋙ (colimit D).1) ⋙ underlyingAdditive k) W ≫
            (eStalk (colimit D)).hom ≫ (underlyingAdditive k).map (SMod.map φ) =
            (underlyingAdditive k).map (colimit.ι ((OpenNhds.inclusion x).op ⋙ (colimit D).1) W) ≫
              (underlyingAdditive k).map (SMod.map φ) := by
          erw [← Category.assoc, h1]; rfl
        have hmid : (underlyingAdditive k).map (φ.1.app (op ((OpenNhds.inclusion x).obj W.unop))) ≫
            (underlyingAdditive k).map (colimit.ι ((OpenNhds.inclusion x).op ⋙ c.pt.1) W) =
            (underlyingAdditive k).map (colimit.ι ((OpenNhds.inclusion x).op ⋙ (colimit D).1) W) ≫
            (underlyingAdditive k).map (SMod.map φ) := by
          have hst : φ.1.app (op ((OpenNhds.inclusion x).obj W.unop)) ≫
              colimit.ι ((OpenNhds.inclusion x).op ⋙ c.pt.1) W =
              colimit.ι ((OpenNhds.inclusion x).op ⋙ (colimit D).1) W ≫ SMod.map φ :=
            (colimit.ι_map ((OpenNhds.inclusion x).op.whiskerLeft φ.1) W).symm
          have hR_comp : (underlyingAdditive k).map (colimit.ι ((OpenNhds.inclusion x).op ⋙ (colimit D).1) W ≫ SMod.map φ) =
              (underlyingAdditive k).map (colimit.ι ((OpenNhds.inclusion x).op ⋙ (colimit D).1) W) ≫
              (underlyingAdditive k).map (SMod.map φ) :=
            (underlyingAdditive k).map_comp _ _
          rw [← (underlyingAdditive k).map_comp, ← hR_comp]
          exact congrArg (underlyingAdditive k).map hst
        exact hL.trans (hmid.trans hR.symm)
      have : IsIso ((eStalk (colimit D)).hom ≫ (underlyingAdditive k).map (SMod.map φ)) := by
        have := hIsoMod; infer_instance
      rw [← hnat] at this
      exact IsIso.of_isIso_comp_right _ (eStalk c.pt).hom
    exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ((forgetScalars X k).map φ)
  have hSecIso : ∀ W : (Opens X)ᵒᵖ, IsIso (φ.1.app W) := fun W ↦ by
    have hW : IsIso ((underlyingAdditive k).map (φ.1.app W)) :=
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        (evaluation _ _).obj W).map_isIso ((forgetScalars X k).map φ)
    exact isIso_of_reflects_iso (φ.1.app W) (underlyingAdditive k)
  have : IsIso ((TopCat.Sheaf.forget (ModuleCat.{u} k) X).map φ) :=
    NatIso.isIso_of_isIso_app φ.1
  exact isIso_of_reflects_iso φ (TopCat.Sheaf.forget (ModuleCat.{u} k) X)

/-- Filtered colimit `J^• = colim_j I^•(K_{U_j})` of the Godement injective resolutions. -/
abbrev filteredGodementComplex {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (U : J ⥤ Opens X) :
    CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ :=
  colimit (U ⋙ openExtensionByZeroFunctor X k ⋙ godementComplexFunctor X k)

/-- Every term `(filteredGodementComplex U).X n` is compact-soft after forgetting scalars
(hence `Γ`-acyclic in all positive degrees over a compact Hausdorff space `X`). -/
theorem isSoft_forgotten_filteredGodementComplex [CompactSpace X] [T2Space X]
    {k : Type u} [Field k] {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (U : J ⥤ Opens X) (n : ℕ) :
    IsSoft ((forgetScalars X k).obj ((filteredGodementComplex (X := X) (k := k) U).X n)) := by
  let ev := HomologicalComplex.eval (X.Sheaf (ModuleCat.{u} k)) (ComplexShape.up ℕ) n
  let hc : IsColimit (ev.mapCocone (colimit.cocone
      (U ⋙ openExtensionByZeroFunctor X k ⋙ godementComplexFunctor X k))) :=
    isColimitOfPreserves ev (colimit.isColimit _)
  exact isSoft_forgotten_of_isFilteredColimit_flasque hc fun j ↦ by
    change TopCat.Sheaf.IsFlasque
      ((godementResolution k (OpenExtensionByZero.sheaf (X := X) k (U.obj j))).cocomplex.X n)
    exact moduleInjective_isFlasque _

/-- Every term of `filteredGodementComplex U` has vanishing positive-degree scalar cohomology
`moduleH` on a compact Hausdorff space `X` (in every characteristic). -/
theorem subsingleton_moduleH_filteredGodementComplex [CompactSpace X] [T2Space X]
    {k : Type u} [Field k] {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (U : J ⥤ Opens X) (i n : ℕ) :
    Subsingleton (moduleH ((filteredGodementComplex (X := X) (k := k) U).X i) (n + 1)) :=
  subsingleton_moduleH_of_forgottenIsSoft _ (isSoft_forgotten_filteredGodementComplex U i) n

/-- Canonical cochain comparison `J^• = colim_j I^•(K_{U_j}) ⟶ I^•(K_V)`. -/
def filteredGodementComparison {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    filteredGodementComplex (X := X) (k := k) U ⟶
      (godementComplexFunctor X k).obj (OpenExtensionByZero.sheaf (X := X) k V) :=
  colimit.desc (U ⋙ openExtensionByZeroFunctor X k ⋙ godementComplexFunctor X k)
    ((godementComplexFunctor X k).mapCocone (openExtensionCocone U V hUV))

/-- Filtered colimits of quasi-isomorphisms in `HomologicalComplex A c` are quasi-isomorphisms when
`A` is an abelian category with exact colimits of shape `J` (e.g., `AB5`). -/
theorem quasiIso_colimMap_of_hasExactColimitsOfShape {A : Type*} [Category* A] [Abelian A]
    {ι : Type*} {c : ComplexShape ι}
    {J : Type u} [SmallCategory J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
    {F G : J ⥤ HomologicalComplex A c} (α : F ⟶ G) (hα : ∀ j, QuasiIso (α.app j)) :
    QuasiIso (colimMap α) := by
  let colA : (J ⥤ A) ⥤ A := Limits.colim
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let p := c.prev n
  let q := c.next n
  let scF : ShortComplex (J ⥤ A) :=
    { X₁ := F ⋙ HomologicalComplex.eval A c p
      X₂ := F ⋙ HomologicalComplex.eval A c n
      X₃ := F ⋙ HomologicalComplex.eval A c q
      f := { app j := (F.obj j).d p n, naturality i j u := (F.map u).comm p n }
      g := { app j := (F.obj j).d n q, naturality i j u := (F.map u).comm n q }
      zero := by apply NatTrans.ext; funext j; exact (F.obj j).d_comp_d p n q }
  let scG : ShortComplex (J ⥤ A) :=
    { X₁ := G ⋙ HomologicalComplex.eval A c p
      X₂ := G ⋙ HomologicalComplex.eval A c n
      X₃ := G ⋙ HomologicalComplex.eval A c q
      f := { app j := (G.obj j).d p n, naturality i j u := (G.map u).comm p n }
      g := { app j := (G.obj j).d n q, naturality i j u := (G.map u).comm n q }
      zero := by apply NatTrans.ext; funext j; exact (G.obj j).d_comp_d p n q }
  let φ : scF ⟶ scG :=
    { τ₁ := { app j := (α.app j).f p, naturality i j u := congrArg (fun m ↦ m.f p) (α.naturality u) }
      τ₂ := { app j := (α.app j).f n, naturality i j u := congrArg (fun m ↦ m.f n) (α.naturality u) }
      τ₃ := { app j := (α.app j).f q, naturality i j u := congrArg (fun m ↦ m.f q) (α.naturality u) }
      comm₁₂ := by ext j; exact (α.app j).comm p n
      comm₂₃ := by ext j; exact (α.app j).comm n q }
  let eF : scF.map colA ≅ (colimit F).sc n :=
    ShortComplex.isoMk
      (preservesColimitIso (HomologicalComplex.eval A c p) F).symm
      (preservesColimitIso (HomologicalComplex.eval A c n) F).symm
      (preservesColimitIso (HomologicalComplex.eval A c q) F).symm
      (colimit.hom_ext fun j ↦ by
        change colimit.ι scF.X₁ j ≫
            (preservesColimitIso (HomologicalComplex.eval A c p) F).inv ≫
            (colimit F).d p n =
          colimit.ι scF.X₁ j ≫ colimMap scF.f ≫
            (preservesColimitIso (HomologicalComplex.eval A c n) F).inv
        rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
        exact (colimit.ι F j).comm p n)
      (colimit.hom_ext fun j ↦ by
        change colimit.ι scF.X₂ j ≫
            (preservesColimitIso (HomologicalComplex.eval A c n) F).inv ≫
            (colimit F).d n q =
          colimit.ι scF.X₂ j ≫ colimMap scF.g ≫
            (preservesColimitIso (HomologicalComplex.eval A c q) F).inv
        rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
        exact (colimit.ι F j).comm n q)
  let eG : scG.map colA ≅ (colimit G).sc n :=
    ShortComplex.isoMk
      (preservesColimitIso (HomologicalComplex.eval A c p) G).symm
      (preservesColimitIso (HomologicalComplex.eval A c n) G).symm
      (preservesColimitIso (HomologicalComplex.eval A c q) G).symm
      (colimit.hom_ext fun j ↦ by
        change colimit.ι scG.X₁ j ≫
            (preservesColimitIso (HomologicalComplex.eval A c p) G).inv ≫
            (colimit G).d p n =
          colimit.ι scG.X₁ j ≫ colimMap scG.f ≫
            (preservesColimitIso (HomologicalComplex.eval A c n) G).inv
        rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
        exact (colimit.ι G j).comm p n)
      (colimit.hom_ext fun j ↦ by
        change colimit.ι scG.X₂ j ≫
            (preservesColimitIso (HomologicalComplex.eval A c n) G).inv ≫
            (colimit G).d n q =
          colimit.ι scG.X₂ j ≫ colimMap scG.g ≫
            (preservesColimitIso (HomologicalComplex.eval A c q) G).inv
        rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
        exact (colimit.ι G j).comm n q)
  have hcomm : colA.mapShortComplex.map φ ≫ eG.hom =
      eF.hom ≫ (HomologicalComplex.shortComplexFunctor A c n).map (colimMap α) := by
    ext
    · apply colimit.hom_ext; intro j
      change colimit.ι scF.X₁ j ≫ colimMap φ.τ₁ ≫
          (preservesColimitIso (HomologicalComplex.eval A c p) G).inv =
        colimit.ι scF.X₁ j ≫ (preservesColimitIso (HomologicalComplex.eval A c p) F).inv ≫
          (colimMap α).f p
      rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
      exact (congrArg (fun m ↦ m.f p) (ι_colimMap α j)).symm
    · apply colimit.hom_ext; intro j
      change colimit.ι scF.X₂ j ≫ colimMap φ.τ₂ ≫
          (preservesColimitIso (HomologicalComplex.eval A c n) G).inv =
        colimit.ι scF.X₂ j ≫ (preservesColimitIso (HomologicalComplex.eval A c n) F).inv ≫
          (colimMap α).f n
      rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
      exact (congrArg (fun m ↦ m.f n) (ι_colimMap α j)).symm
    · apply colimit.hom_ext; intro j
      change colimit.ι scF.X₃ j ≫ colimMap φ.τ₃ ≫
          (preservesColimitIso (HomologicalComplex.eval A c q) G).inv =
        colimit.ι scF.X₃ j ≫ (preservesColimitIso (HomologicalComplex.eval A c q) F).inv ≫
          (colimMap α).f q
      rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
      exact (congrArg (fun m ↦ m.f q) (ι_colimMap α j)).symm
  have hφIsoApp : ∀ j : J, IsIso ((ShortComplex.homologyMap φ).app j) := fun j ↦ by
    have := hα j
    have hAt : IsIso (HomologicalComplex.homologyMap (α.app j) n) :=
      (quasiIsoAt_iff_isIso_homologyMap (α.app j) n).1 ((quasiIso_iff _).1 (hα j) n)
    let evj := (evaluation J A).obj j
    have : IsIso (ShortComplex.homologyMap (evj.mapShortComplex.map φ)) := hAt
    have hnat := ShortComplex.mapHomologyIso_hom_naturality φ evj
    have : IsIso (ShortComplex.homologyMap (evj.mapShortComplex.map φ) ≫
        (scG.mapHomologyIso evj).hom) := inferInstance
    rw [hnat] at this
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (scF.mapHomologyIso evj).hom
      ((ShortComplex.homologyMap φ).app j) _ this
  have hφIso : IsIso (ShortComplex.homologyMap φ) := NatIso.isIso_of_isIso_app _
  have hcolHomIso : IsIso (ShortComplex.homologyMap (colA.mapShortComplex.map φ)) := by
    have hnat := ShortComplex.mapHomologyIso_hom_naturality φ colA
    have : IsIso ((scF.mapHomologyIso colA).hom ≫ colA.map (ShortComplex.homologyMap φ)) := by
      have := hφIso; infer_instance
    rw [← hnat] at this
    exact IsIso.of_isIso_comp_right (ShortComplex.homologyMap (colA.mapShortComplex.map φ))
      (scG.mapHomologyIso colA).hom
  have hSq : ShortComplex.homologyMap (colA.mapShortComplex.map φ) ≫
      ShortComplex.homologyMap eG.hom =
      ShortComplex.homologyMap eF.hom ≫ HomologicalComplex.homologyMap (colimMap α) n := by
    have h := congrArg (ShortComplex.homologyFunctor A).map hcomm
    rw [(ShortComplex.homologyFunctor A).map_comp, (ShortComplex.homologyFunctor A).map_comp] at h
    exact h
  have : IsIso (ShortComplex.homologyMap (colA.mapShortComplex.map φ) ≫
      ShortComplex.homologyMap eG.hom) := by
    have := hcolHomIso; infer_instance
  rw [hSq] at this
  exact IsIso.of_isIso_comp_left (ShortComplex.homologyMap eF.hom) _

/-- The canonical comparison `J^• = colim_j I^•(K_{U_j}) ⟶ I^•(K_V)` is a quasi-isomorphism in
`CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ`. -/
theorem quasiIso_filteredGodementComparison {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    QuasiIso (filteredGodementComparison (X := X) (k := k) U V hUV) := by
  let D := U ⋙ openExtensionByZeroFunctor X k
  let s0 := CochainComplex.single₀ (X.Sheaf (ModuleCat.{u} k))
  let α : D ⋙ s0 ⟶ D ⋙ godementComplexFunctor X k :=
    { app j := (godementResolution k (D.obj j)).ι
      naturality i j f := by
        apply HomologicalComplex.hom_ext
        intro n
        cases n with
        | zero =>
          change (D.map f) ≫ (godementUnit X k).app (D.obj j) =
            (godementUnit X k).app (D.obj i) ≫ (godementFunctor X k).map (D.map f)
          exact (godementUnit X k).naturality (D.map f)
        | succ m =>
          apply Limits.IsZero.eq_of_src
          exact HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (D.obj i) (m + 1) (by omega) }
  have hα : ∀ j, QuasiIso (α.app j) := fun j ↦ (godementResolution k (D.obj j)).quasiIso
  have hcolα : QuasiIso (colimMap α) := quasiIso_colimMap_of_hasExactColimitsOfShape α hα
  let cOpen := openExtensionCocone (X := X) (k := k) U V hUV
  have hcOpen : IsColimit cOpen := isColimit_openExtensionCocone U V hUV
  have hs0Iso : IsIso (colimit.desc (D ⋙ s0) (s0.mapCocone cOpen)) := by
    have hdeg : ∀ n : ℕ, IsIso ((colimit.desc (D ⋙ s0) (s0.mapCocone cOpen)).f n) := fun n ↦ by
      cases n with
      | zero =>
        let ev0 := HomologicalComplex.eval (X.Sheaf (ModuleCat.{u} k)) (.up ℕ) 0
        have hc0 : IsColimit (ev0.mapCocone (colimit.cocone (D ⋙ s0))) :=
          isColimitOfPreserves ev0 (colimit.isColimit (D ⋙ s0))
        have hcomp : (colimit.desc (D ⋙ s0) (s0.mapCocone cOpen)).f 0 =
            (hc0.coconePointUniqueUpToIso hcOpen).hom := by
          apply hc0.hom_ext
          intro j
          have hR := IsColimit.comp_coconePointUniqueUpToIso_hom hc0 hcOpen j
          exact (congrArg (fun m ↦ m.f 0) (colimit.ι_desc (s0.mapCocone cOpen) j)).trans hR.symm
        rw [hcomp]
        exact (hc0.coconePointUniqueUpToIso hcOpen).isIso_hom
      | succ m =>
        let ev := HomologicalComplex.eval (X.Sheaf (ModuleCat.{u} k)) (.up ℕ) (m + 1)
        have hc := isColimitOfPreserves ev (colimit.isColimit (D ⋙ s0))
        have hz1 : IsZero ((colimit (D ⋙ s0)).X (m + 1)) := by
          rw [IsZero.iff_id_eq_zero]
          apply hc.hom_ext
          intro j
          apply Limits.IsZero.eq_of_src
          exact HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (D.obj j) (m + 1) (by omega)
        have hz2 : IsZero ((s0.obj cOpen.pt).X (m + 1)) :=
          HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 cOpen.pt (m + 1) (by omega)
        exact ⟨⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩⟩
    exact HomologicalComplex.Hom.isIso_of_components _
  have htri : colimMap α ≫ filteredGodementComparison U V hUV =
      colimit.desc (D ⋙ s0) (s0.mapCocone cOpen) ≫ (godementResolution k cOpen.pt).ι := by
    apply colimit.hom_ext
    intro j
    dsimp only [filteredGodementComparison]
    erw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero =>
      change (godementUnit X k).app (D.obj j) ≫ (godementFunctor X k).map (cOpen.ι.app j) =
        cOpen.ι.app j ≫ (godementUnit X k).app cOpen.pt
      exact ((godementUnit X k).naturality (cOpen.ι.app j)).symm
    | succ m =>
      apply Limits.IsZero.eq_of_src
      exact HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (D.obj j) (m + 1) (by omega)
  have : IsIso (colimit.desc (D ⋙ s0) (s0.mapCocone cOpen)) := hs0Iso
  have : QuasiIso (colimit.desc (D ⋙ s0) (s0.mapCocone cOpen)) := inferInstance
  have : QuasiIso (godementResolution k cOpen.pt).ι := (godementResolution k cOpen.pt).quasiIso
  have hcompQ : QuasiIso (colimMap α ≫ filteredGodementComparison U V hUV) := by
    rw [htri]
    exact quasiIso_comp (colimit.desc (D ⋙ s0) (s0.mapCocone cOpen))
      (godementResolution k cOpen.pt).ι
  have := hcolα
  have := hcompQ
  exact quasiIso_of_comp_left (colimMap α) (filteredGodementComparison U V hUV)

/-- Cocone `j ↦ C(U_j) ⟶ C(V)` for `borelMooreCochainFunctor X k` on a diagram `U : J ⥤ Opens X`
with union `V`. -/
def borelMooreCochainCocone {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    Cocone (U ⋙ borelMooreCochainFunctor X k) where
  pt := (borelMooreCochainFunctor X k).obj V
  ι :=
    { app j := (borelMooreCochainFunctor X k).map (homOfLE (hUV ▸ le_iSup U.obj j))
      naturality _ _ f := by
        refine ((borelMooreCochainFunctor X k).map_comp (U.map f) _).symm.trans ?_
        exact (Category.comp_id _).symm }

/-- **Filtered cochain descent (chain-level)**: On a compact Hausdorff space `X`, for any field `k`
and any filtered diagram `U : J ⥤ Opens X` with union `⨆ j, U.obj j = V`, the canonical map
`colim_j C(U_j) ⟶ C(V)` in `CochainComplex (ModuleCat.{u} k) ℕ` is a quasi-isomorphism. -/
theorem quasiIso_borelMooreCochainCocone_desc [CompactSpace X] [T2Space X]
    {k : Type u} [Field k] {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    QuasiIso (colimit.desc (U ⋙ borelMooreCochainFunctor X k)
      (borelMooreCochainCocone U V hUV)) := by
  let D := U ⋙ openExtensionByZeroFunctor X k ⋙ godementComplexFunctor X k
  let ΓC := (moduleGlobalSections X k).mapHomologicalComplex (.up ℕ)
  have : PreservesColimitsOfShape J (moduleGlobalSections X k) :=
    preservesColimitsOfShape_moduleGlobalSections k J
  have hΓCol : IsColimit (ΓC.mapCocone (colimit.cocone D)) := by
    apply HomologicalComplex.isColimitOfEval
    intro n
    exact isColimitOfPreserves (moduleGlobalSections X k)
      (isColimitOfPreserves (HomologicalComplex.eval _ (.up ℕ) n) (colimit.isColimit D))
  let eΓ : colimit (U ⋙ borelMooreCochainFunctor X k) ≅
      ΓC.obj (filteredGodementComplex U) :=
    (colimit.isColimit _).coconePointUniqueUpToIso hΓCol
  have hqΓ : QuasiIso (ΓC.map (filteredGodementComparison U V hUV)) :=
    quasiIso_ringModuleGlobalSections_of_forgottenIsSoft_nat
      (isSoft_forgotten_filteredGodementComplex U)
      (fun n ↦ by
        have hfl1 : TopCat.Sheaf.IsFlasque
            (((godementComplexFunctor X k).obj (OpenExtensionByZero.sheaf (X := X) k V)).X n) := by
          change TopCat.Sheaf.IsFlasque
            ((godementResolution k (OpenExtensionByZero.sheaf (X := X) k V)).cocomplex.X n)
          exact moduleInjective_isFlasque _
        have : TopCat.Sheaf.IsFlasque ((forgetScalars X k).obj
            (((godementComplexFunctor X k).obj (OpenExtensionByZero.sheaf (X := X) k V)).X n)) :=
          (forgetScalars_isFlasque_iff X k _).2 hfl1
        exact isSoft_of_isFlasque _)
      (filteredGodementComparison U V hUV)
      (quasiIso_filteredGodementComparison U V hUV)
  have hfac : colimit.desc (U ⋙ borelMooreCochainFunctor X k) (borelMooreCochainCocone U V hUV) =
      eΓ.hom ≫ ΓC.map (filteredGodementComparison U V hUV) := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc]
    have h1 : colimit.ι (U ⋙ borelMooreCochainFunctor X k) j ≫ eΓ.hom =
        ΓC.map (colimit.ι D j) :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hΓCol j
    erw [← Category.assoc, h1, ← ΓC.map_comp]
    exact congrArg ΓC.map
      (colimit.ι_desc ((godementComplexFunctor X k).mapCocone (openExtensionCocone U V hUV)) j).symm
  rw [hfac]
  have := hqΓ
  exact quasiIso_comp eΓ.hom (ΓC.map (filteredGodementComparison U V hUV))

/-- **Filtered cohomology isomorphism**: For every `n : ℕ`, the canonical map
`colim_j H^n(C(U_j)) ⟶ H^n(C(V))` is an isomorphism in `ModuleCat.{u} k`. -/
def borelMooreCochainHomologyColimitIso [CompactSpace X] [T2Space X]
    {k : Type u} [Field k] {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) (n : ℕ) :
    colimit (U ⋙ borelMooreCochainFunctor X k ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℕ) n) ≅
      ((borelMooreCochainFunctor X k).obj V).homology n := by
  let Hn := HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℕ) n
  have := quasiIso_borelMooreCochainCocone_desc (X := X) (k := k) U V hUV
  have hDescIso : IsIso (Hn.map (colimit.desc (U ⋙ borelMooreCochainFunctor X k)
      (borelMooreCochainCocone U V hUV))) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 this n)
  let colA : (J ⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k := Limits.colim
  let p := (ComplexShape.up ℕ).prev n
  let q := (ComplexShape.up ℕ).next n
  let scF : ShortComplex (J ⥤ ModuleCat.{u} k) :=
    { X₁ := (U ⋙ borelMooreCochainFunctor X k) ⋙ HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) p
      X₂ := (U ⋙ borelMooreCochainFunctor X k) ⋙ HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) n
      X₃ := (U ⋙ borelMooreCochainFunctor X k) ⋙ HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) q
      f := { app j := ((U ⋙ borelMooreCochainFunctor X k).obj j).d p n
             naturality i j u := ((U ⋙ borelMooreCochainFunctor X k).map u).comm p n }
      g := { app j := ((U ⋙ borelMooreCochainFunctor X k).obj j).d n q
             naturality i j u := ((U ⋙ borelMooreCochainFunctor X k).map u).comm n q }
      zero := by apply NatTrans.ext; funext j; exact ((U ⋙ borelMooreCochainFunctor X k).obj j).d_comp_d p n q }
  let eObj : U ⋙ borelMooreCochainFunctor X k ⋙ Hn ≅ scF.homology :=
    NatIso.ofComponents (fun j ↦ scF.mapHomologyIso ((evaluation J (ModuleCat.{u} k)).obj j))
      (fun u ↦ by
        change ShortComplex.homologyMap (scF.mapNatTrans ((evaluation J (ModuleCat.{u} k)).map u)) ≫
            (scF.mapHomologyIso ((evaluation J (ModuleCat.{u} k)).obj _)).hom =
          (scF.mapHomologyIso ((evaluation J (ModuleCat.{u} k)).obj _)).hom ≫
            ((evaluation J (ModuleCat.{u} k)).map u).app scF.homology
        rw [NatTrans.app_homology, Iso.hom_inv_id_assoc])
  let eCol : colimit (U ⋙ borelMooreCochainFunctor X k ⋙ Hn) ≅
      (colimit (U ⋙ borelMooreCochainFunctor X k)).homology n :=
    (colim.mapIso eObj) ≪≫ (scF.mapHomologyIso colA).symm ≪≫
      ShortComplex.homologyMapIso (ShortComplex.isoMk
        (preservesColimitIso (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) p) _).symm
        (preservesColimitIso (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) n) _).symm
        (preservesColimitIso (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) q) _).symm
        (colimit.hom_ext fun j ↦ by
          change colimit.ι scF.X₁ j ≫
              (preservesColimitIso (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) p) _).inv ≫
              (colimit (U ⋙ borelMooreCochainFunctor X k)).d p n =
            colimit.ι scF.X₁ j ≫ colimMap scF.f ≫
              (preservesColimitIso (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) n) _).inv
          rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
          exact (colimit.ι (U ⋙ borelMooreCochainFunctor X k) j).comm p n)
        (colimit.hom_ext fun j ↦ by
          change colimit.ι scF.X₂ j ≫
              (preservesColimitIso (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) n) _).inv ≫
              (colimit (U ⋙ borelMooreCochainFunctor X k)).d n q =
            colimit.ι scF.X₂ j ≫ colimMap scF.g ≫
              (preservesColimitIso (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) q) _).inv
          rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
          exact (colimit.ι (U ⋙ borelMooreCochainFunctor X k) j).comm n q))
  exact eCol ≪≫ @asIso _ _ _ _ _ hDescIso

/-- Dual Borel–Moore cone `H_BM(V) ⟶ (H_BM(U_j))_{j ∈ Jᵒᵖ}` in `ChainComplex (ModuleCat.{u} k) ℤ`. -/
def borelMooreCone {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    Cone (U.op ⋙ borelMooreFunctor X k) :=
  (dualChainComplexFunctor k).mapCone (borelMooreCochainCocone U V hUV).op

end FilteredBorelMooreCochains

/-! ### Section 5: Derived `∞`-Categorical Filtered Colimit and Dual Limit in `ModCat k` -/

section DerivedFilteredDescent

open EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra MonoidalCategory
open MorphismProperty SSet LeanFormalizations.Quasicategories
open HigherToposTheory.ChainComplexMappingGroups HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial SSet.modelCategoryQuillen ZeroObject

attribute [local instance] HigherToposTheory.kanQuillenModelCategory

/-! #### Part 5.1: Quasi-isomorphisms over a field induce weak equivalences on mapping spaces -/

/-- Explicit mapping cone of a chain map `f : C ⟶ D` in `ChainComplex (ModuleCat.{u} k) ℤ`, with
`X n = C_{n - 1} × D_n` and differential `(c, d) ↦ (-d_C c, f c + d_D d)`. -/
private def mappingConeChain {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D) :
    ChainComplex (ModuleCat.{u} k) ℤ where
  X n := ModuleCat.of k (C.X (n - 1) × D.X n)
  d n m :=
    if h : m + 1 = n then
      ModuleCat.ofHom
        { toFun := fun p ↦ (-(C.d (n - 1) (m - 1)).hom p.1,
            (f.f (n - 1) ≫ eqToHom (congrArg D.X (by omega))).hom p.1 + (D.d n m).hom p.2)
          map_add' := fun p q ↦ Prod.ext (by simp [add_comm]) (by simp; abel)
          map_smul' := fun r p ↦ Prod.ext (by simp) (by simp) }
    else 0
  shape n m hnm := by
    simp only [ComplexShape.down_Rel] at hnm
    simp [hnm]
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.down_Rel] at hij hjl
    simp only [hij, hjl, ↓reduceDIte]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change -((C.d (j - 1) (l - 1)).hom (-(C.d (i - 1) (j - 1)).hom p.1)) = 0
      rw [map_neg, neg_neg]
      exact ConcreteCategory.congr_hom (C.d_comp_d (i - 1) (j - 1) (l - 1)) p.1
    · change (f.f (j - 1) ≫ eqToHom (congrArg D.X (by omega))).hom (-(C.d (i - 1) (j - 1)).hom p.1) +
        (D.d j l).hom ((f.f (i - 1) ≫ eqToHom (congrArg D.X (by omega))).hom p.1 +
          (D.d i j).hom p.2) = 0
      have hDD : (D.d j l).hom ((D.d i j).hom p.2) = 0 :=
        ConcreteCategory.congr_hom (D.d_comp_d i j l) p.2
      rw [map_neg, map_add, hDD, add_zero]
      have hcomm : C.d (i - 1) (j - 1) ≫ f.f (j - 1) ≫ eqToHom (congrArg D.X (by omega)) =
          (f.f (i - 1) ≫ eqToHom (congrArg D.X (by omega))) ≫ D.d j l := by
        have hc := f.comm (i - 1) (j - 1)
        have heq1 : i - 1 = j := by omega
        have heq2 : j - 1 = l := by omega
        subst heq1; subst heq2
        exact hc.symm
      have hval := ConcreteCategory.congr_hom hcomm p.1
      change (f.f (j - 1) ≫ eqToHom _).hom ((C.d (i - 1) (j - 1)).hom p.1) =
        (D.d j l).hom ((f.f (i - 1) ≫ eqToHom _).hom p.1) at hval
      rw [hval, neg_add_cancel]

/-- Elementwise exactness characterization in `ChainComplex (ModuleCat.{u} k) ℤ`. -/
private theorem exactAt_chain_iff_elements {k : Type u} [Field k]
    (M : ChainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    M.ExactAt n ↔ ∀ x : M.X n, (M.d n (n - 1)).hom x = 0 →
      ∃ y : M.X (n + 1), (M.d (n + 1) n).hom y = x := by
  have hprev : (ComplexShape.down ℤ).prev n = n + 1 := ComplexShape.prev_eq' _ (by simp)
  have hnext : (ComplexShape.down ℤ).next n = n - 1 := ComplexShape.next_eq' _ (by simp)
  rw [HomologicalComplex.exactAt_iff]
  have hsc := (M.sc n).moduleCat_exact_iff
  rw [hsc]
  change (∀ x : M.X n, (M.d n ((ComplexShape.down ℤ).next n)).hom x = 0 →
      ∃ y : M.X ((ComplexShape.down ℤ).prev n), (M.d ((ComplexShape.down ℤ).prev n) n).hom y = x) ↔ _
  rw [hprev, hnext]

/-- Helper: in `ShortComplex (ModuleCat.{u} k)`, a cycle `x ∈ ker S.g` maps to `0` in `S.homology`
iff `x` is in the image of `S.f`. -/
private theorem moduleCatLeftHomologyData_π_eq_zero_iff {k : Type u} [Field k]
    (S : ShortComplex (ModuleCat.{u} k)) (x : LinearMap.ker S.g.hom) :
    (S.moduleCatLeftHomologyData.π).hom x = 0 ↔ ∃ y : S.X₁, S.f.hom y = x.1 := by
  change Submodule.mkQ (LinearMap.range S.moduleCatToCycles) x = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩

private theorem eqToHom_comp_d {k : Type u} [Field k]
    (C : ChainComplex (ModuleCat.{u} k) ℤ) {a b c : ℤ} (h : a = b) :
    eqToHom (congrArg C.X h) ≫ C.d b c = C.d a c := by
  subst h; simp

private theorem d_comp_eqToHom {k : Type u} [Field k]
    (C : ChainComplex (ModuleCat.{u} k) ℤ) {a b c : ℤ} (h : b = c) :
    C.d a b ≫ eqToHom (congrArg C.X h) = C.d a c := by
  subst h; simp

private theorem eqToHom_comp_f_comp_eqToHom {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) :
    eqToHom (congrArg C.X h) ≫ f.f b ≫ eqToHom (congrArg D.X h.symm) = f.f a := by
  subst h; simp

private theorem homotopy_comp_eqToHom {k : Type u} [Field k]
    {M : ChainComplex (ModuleCat.{u} k) ℤ} (s : Homotopy (𝟙 M) 0) {a b c : ℤ} (h : b = c) :
    s.hom a b ≫ eqToHom (congrArg M.X h) = s.hom a c := by
  subst h; simp

private theorem eqToHom_comp_homotopy {k : Type u} [Field k]
    {M : ChainComplex (ModuleCat.{u} k) ℤ} (s : Homotopy (𝟙 M) 0) {a b c : ℤ} (h : a = b) :
    eqToHom (congrArg M.X h) ≫ s.hom b c = s.hom a c := by
  subst h; simp

private theorem mappingConeChain_d_apply {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D) {n m : ℤ} (h : m + 1 = n)
    (p : C.X (n - 1) × D.X n) :
    ((mappingConeChain f).d n m).hom p =
      (-(C.d (n - 1) (m - 1)).hom p.1,
        (f.f (n - 1) ≫ eqToHom (congrArg D.X (by omega : n - 1 = m))).hom p.1 + (D.d n m).hom p.2) := by
  simp only [mappingConeChain, h, ↓reduceDIte, ModuleCat.hom_ofHom]
  rfl

/-- The mapping cone of any quasi-isomorphism in `ChainComplex (ModuleCat.{u} k) ℤ` is acyclic. -/
private theorem exactAt_mappingConeChain_of_quasiIso {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D) (hf : QuasiIso f) (n : ℤ) :
    (mappingConeChain f).ExactAt n := by
  rw [exactAt_chain_iff_elements]
  intro ⟨c, d⟩ hcd
  have hdn : n - 1 + 1 = n := by omega
  rw [mappingConeChain_d_apply f hdn] at hcd
  have h1 : (C.d (n - 1) (n - 1 - 1)).hom c = 0 := by
    have := congrArg Prod.fst hcd
    change -((C.d (n - 1) (n - 1 - 1)).hom c) = 0 at this
    exact neg_eq_zero.mp this
  have h2 : (f.f (n - 1) ≫ eqToHom (congrArg D.X (rfl : n - 1 = n - 1))).hom c +
      (D.d n (n - 1)).hom d = 0 :=
    congrArg Prod.snd hcd
  have hqPrev : QuasiIsoAt f (n - 1) := (quasiIso_iff f).1 hf (n - 1)
  have hqCurr : QuasiIsoAt f n := (quasiIso_iff f).1 hf n
  have hIsoPrev : IsIso (HomologicalComplex.homologyMap f (n - 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap f (n - 1)).1 hqPrev
  have hIsoCurr : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).1 hqCurr
  have hprev_C : (ComplexShape.down ℤ).prev (n - 1) = n := ComplexShape.prev_eq' _ (by simp)
  have hnext_C : (ComplexShape.down ℤ).next (n - 1) = n - 1 - 1 := ComplexShape.next_eq' _ (by simp)
  have hprev_D : (ComplexShape.down ℤ).prev n = n + 1 := ComplexShape.prev_eq' _ (by simp)
  have hnext_D : (ComplexShape.down ℤ).next n = n - 1 := ComplexShape.next_eq' _ (by simp)
  -- Naturality helper: moduleCatLeftHomologyData.π commutes with homologyMap on cycles.
  have hpiNat : ∀ (m : ℤ) (z : LinearMap.ker ((C.sc m).g.hom))
      (fz : LinearMap.ker ((D.sc m).g.hom)), fz.1 = (f.f m).hom z.1 →
      (D.sc m).moduleCatHomologyIso.hom.hom
        ((HomologicalComplex.homologyMap f m).hom
          ((C.sc m).moduleCatHomologyIso.inv.hom ((C.sc m).moduleCatLeftHomologyData.π.hom z))) =
        (D.sc m).moduleCatLeftHomologyData.π.hom fz := by
    intro m z fz hfz
    let φm := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) (.down ℤ) m).map f
    have hcycEq : (D.sc m).moduleCatCyclesIso.hom.hom
        ((ShortComplex.cyclesMap φm).hom ((C.sc m).moduleCatCyclesIso.inv.hom z)) = fz := by
      apply Subtype.ext
      have hi1 := ConcreteCategory.congr_hom (D.sc m).moduleCatCyclesIso_hom_i
        ((ShortComplex.cyclesMap φm).hom ((C.sc m).moduleCatCyclesIso.inv.hom z))
      have hi2 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φm)
        ((C.sc m).moduleCatCyclesIso.inv.hom z)
      have hi3 := ConcreteCategory.congr_hom (C.sc m).moduleCatCyclesIso_inv_iCycles z
      change ((D.sc m).moduleCatLeftHomologyData.i.hom
          ((D.sc m).moduleCatCyclesIso.hom.hom _)) = _ at hi1
      change ((D.sc m).iCycles.hom ((ShortComplex.cyclesMap φm).hom _)) =
        (f.f m).hom ((C.sc m).iCycles.hom _) at hi2
      change (C.sc m).iCycles.hom ((C.sc m).moduleCatCyclesIso.inv.hom z) = z.1 at hi3
      exact hi1.trans (hi2.trans ((congrArg (f.f m).hom hi3).trans hfz.symm))
    have h1 := ConcreteCategory.congr_hom (C.sc m).moduleCatCyclesIso_inv_π z
    change (C.sc m).homologyπ.hom ((C.sc m).moduleCatCyclesIso.inv.hom z) =
      (C.sc m).moduleCatHomologyIso.inv.hom ((C.sc m).moduleCatLeftHomologyData.π.hom z) at h1
    rw [← h1]
    have h2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φm)
      ((C.sc m).moduleCatCyclesIso.inv.hom z)
    change (HomologicalComplex.homologyMap f m).hom ((C.sc m).homologyπ.hom _) =
      (D.sc m).homologyπ.hom ((ShortComplex.cyclesMap φm).hom _) at h2
    rw [h2]
    have h3 := ConcreteCategory.congr_hom (D.sc m).π_moduleCatCyclesIso_hom
      ((ShortComplex.cyclesMap φm).hom ((C.sc m).moduleCatCyclesIso.inv.hom z))
    change (D.sc m).moduleCatHomologyIso.hom.hom ((D.sc m).homologyπ.hom _) =
      (D.sc m).moduleCatLeftHomologyData.π.hom ((D.sc m).moduleCatCyclesIso.hom.hom _) at h3
    rw [h3, hcycEq]
  -- Step 1: In degree n-1, f(c) = -d_D(d) is a boundary in D, so c is a boundary in C.
  let cCyc : LinearMap.ker ((C.sc (n - 1)).g.hom) :=
    ⟨c, by
      change (C.d (n - 1) ((ComplexShape.down ℤ).next (n - 1))).hom c = 0
      rw [hnext_C]; exact h1⟩
  have hfc_bdry : (C.sc (n - 1)).moduleCatLeftHomologyData.π.hom cCyc = 0 := by
    let dCyc : LinearMap.ker ((D.sc (n - 1)).g.hom) :=
      ⟨(f.f (n - 1)).hom c, by
        change (D.d (n - 1) ((ComplexShape.down ℤ).next (n - 1))).hom ((f.f (n - 1)).hom c) = 0
        rw [hnext_C]
        have := ConcreteCategory.congr_hom (f.comm (n - 1) (n - 1 - 1)) c
        change (D.d (n - 1) (n - 1 - 1)).hom ((f.f (n - 1)).hom c) =
          (f.f (n - 1 - 1)).hom ((C.d (n - 1) (n - 1 - 1)).hom c) at this
        rw [this, h1, map_zero]⟩
    have hd0 : (D.sc (n - 1)).moduleCatLeftHomologyData.π.hom dCyc = 0 := by
      rw [moduleCatLeftHomologyData_π_eq_zero_iff]
      refine ⟨(eqToHom (congrArg D.X hprev_C.symm)).hom (-d), ?_⟩
      change (D.d ((ComplexShape.down ℤ).prev (n - 1)) (n - 1)).hom
        ((eqToHom (congrArg D.X hprev_C.symm)).hom (-d)) = (f.f (n - 1)).hom c
      have hval := ConcreteCategory.congr_hom (eqToHom_comp_d D (c := n - 1) hprev_C.symm) (-d)
      change (D.d ((ComplexShape.down ℤ).prev (n - 1)) (n - 1)).hom
        ((eqToHom (congrArg D.X hprev_C.symm)).hom (-d)) = (D.d n (n - 1)).hom (-d) at hval
      rw [hval, map_neg]
      have h2' : (f.f (n - 1)).hom c + (D.d n (n - 1)).hom d = 0 := by simpa using h2
      exact (eq_neg_of_add_eq_zero_left h2').symm
    have hcompIso : IsIso ((C.sc (n - 1)).moduleCatHomologyIso.inv ≫
        HomologicalComplex.homologyMap f (n - 1) ≫ (D.sc (n - 1)).moduleCatHomologyIso.hom) :=
      inferInstance
    apply (ConcreteCategory.bijective_of_isIso
      ((C.sc (n - 1)).moduleCatHomologyIso.inv ≫
        HomologicalComplex.homologyMap f (n - 1) ≫ (D.sc (n - 1)).moduleCatHomologyIso.hom)).1
    rw [map_zero]
    exact (hpiNat (n - 1) cCyc dCyc rfl).trans hd0
  rw [moduleCatLeftHomologyData_π_eq_zero_iff] at hfc_bdry
  obtain ⟨c0, hc0⟩ := hfc_bdry
  let c1 : C.X n := (eqToHom (congrArg C.X hprev_C)).hom c0
  have hc1 : (C.d n (n - 1)).hom c1 = c := by
    have hval := ConcreteCategory.congr_hom (eqToHom_comp_d C (c := n - 1) hprev_C) c0
    change (C.d n (n - 1)).hom c1 = _ at hval
    rw [hval]; exact hc0
  -- Step 2: d + f(c1) is a cycle in D_n; by surjectivity of H_n(f), write d + f(c1) = f(c2) + d_D(d1).
  have hcyc : (D.d n (n - 1)).hom (d + (f.f n).hom c1) = 0 := by
    rw [map_add]
    have hcomm := ConcreteCategory.congr_hom (f.comm n (n - 1)) c1
    change (D.d n (n - 1)).hom ((f.f n).hom c1) = (f.f (n - 1)).hom ((C.d n (n - 1)).hom c1) at hcomm
    rw [hcomm, hc1, add_comm]
    simpa using h2
  let zD : LinearMap.ker ((D.sc n).g.hom) :=
    ⟨d + (f.f n).hom c1, by
      change (D.d n ((ComplexShape.down ℤ).next n)).hom _ = 0
      rw [hnext_D]; exact hcyc⟩
  have hcompIsoN : IsIso ((C.sc n).moduleCatHomologyIso.inv ≫
      HomologicalComplex.homologyMap f n ≫ (D.sc n).moduleCatHomologyIso.hom) := inferInstance
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso
    ((C.sc n).moduleCatHomologyIso.inv ≫
      HomologicalComplex.homologyMap f n ≫ (D.sc n).moduleCatHomologyIso.hom)).2
    ((D.sc n).moduleCatLeftHomologyData.π.hom zD)
  obtain ⟨c2Cyc, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hc2_cyc : (C.d n (n - 1)).hom c2Cyc.1 = 0 := by
    have h := c2Cyc.2
    change (C.d n ((ComplexShape.down ℤ).next n)).hom c2Cyc.1 = 0 at h
    rwa [hnext_D] at h
  let fc2Cyc : LinearMap.ker ((D.sc n).g.hom) :=
    ⟨(f.f n).hom c2Cyc.1, by
      change (D.d n ((ComplexShape.down ℤ).next n)).hom _ = 0
      rw [hnext_D]
      have hcomm := ConcreteCategory.congr_hom (f.comm n (n - 1)) c2Cyc.1
      change (D.d n (n - 1)).hom ((f.f n).hom c2Cyc.1) =
        (f.f (n - 1)).hom ((C.d n (n - 1)).hom c2Cyc.1) at hcomm
      rw [hcomm, hc2_cyc, map_zero]⟩
  have hdiff : (D.sc n).moduleCatLeftHomologyData.π.hom (zD - fc2Cyc) = 0 := by
    rw [map_sub]
    have hmap : (D.sc n).moduleCatLeftHomologyData.π.hom fc2Cyc =
        (D.sc n).moduleCatLeftHomologyData.π.hom zD :=
      (hpiNat n c2Cyc fc2Cyc rfl).symm.trans hw
    rw [hmap, sub_self]
  rw [moduleCatLeftHomologyData_π_eq_zero_iff] at hdiff
  obtain ⟨d0, hd0⟩ := hdiff
  let d1 : D.X (n + 1) := (eqToHom (congrArg D.X hprev_D)).hom d0
  have hd1 : (D.d (n + 1) n).hom d1 = d + (f.f n).hom c1 - (f.f n).hom c2Cyc.1 := by
    have hval := ConcreteCategory.congr_hom (eqToHom_comp_d D (c := n) hprev_D) d0
    change (D.d (n + 1) n).hom d1 = _ at hval
    rw [hval]; exact hd0
  -- Step 3: Lift is (c2Cyc.1 - c1, d1) in (mappingConeChain f).X (n + 1) = C_n × D_{n+1}.
  let c2 : C.X n := c2Cyc.1
  have hnn : n = n + 1 - 1 := by omega
  refine ⟨((eqToHom (congrArg C.X hnn)).hom (c2 - c1), d1), ?_⟩
  rw [mappingConeChain_d_apply f (rfl : n + 1 = n + 1)]
  apply Prod.ext
  · have hval := ConcreteCategory.congr_hom (eqToHom_comp_d C (c := n - 1) hnn) (c2 - c1)
    change (C.d (n + 1 - 1) (n - 1)).hom ((eqToHom (congrArg C.X hnn)).hom (c2 - c1)) =
      (C.d n (n - 1)).hom (c2 - c1) at hval
    rw [hval, map_sub, hc2_cyc, hc1, zero_sub, neg_neg]
  · dsimp only
    have hval := ConcreteCategory.congr_hom (eqToHom_comp_f_comp_eqToHom f hnn) (c2 - c1)
    change (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X hnn.symm)).hom
      ((eqToHom (congrArg C.X hnn)).hom (c2 - c1)) = (f.f n).hom (c2 - c1) at hval
    rw [hval, map_sub, hd1]
    change (f.f n).hom c2 - (f.f n).hom c1 + (d + (f.f n).hom c1 - (f.f n).hom c2) = d
    abel

set_option backward.isDefEq.respectTransparency false in
/-- Over a field `k`, every quasi-isomorphism `f : C ⟶ D` in `ChainComplex (ModuleCat.{u} k) ℤ`
admits a chain homotopy inverse `g : D ⟶ C`. -/
theorem exists_homotopyEquiv_of_quasiIso {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D) (hf : QuasiIso f) :
    ∃ (g : D ⟶ C), Nonempty (Homotopy (f ≫ g) (𝟙 C)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 D)) := by
  let M := mappingConeChain f
  obtain ⟨s⟩ := nonempty_homotopy_id_zero_of_acyclic M (fun m ↦ by
    have hz := (exactAt_mappingConeChain_of_quasiIso f hf m).isZero_homology
    exact ⟨fun x y ↦ by
      have hx := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) x
      have hy := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) y
      exact hx.trans hy.symm⟩)
  -- Block components of s.hom n (n + 1) : C_{n-1} × D_n ⟶ C_n × D_{n+1}
  let s_n (n : ℤ) : C.X (n - 1) × D.X n →ₗ[k] C.X (n + 1 - 1) × D.X (n + 1) :=
    (s.hom n (n + 1)).hom
  let g_f (n : ℤ) : D.X n ⟶ C.X n :=
    ModuleCat.ofHom
      { toFun := fun d ↦ (eqToHom (congrArg C.X (by omega : n + 1 - 1 = n))).hom (s_n n (0, d)).1
        map_add' := fun d₁ d₂ ↦ by
          have : ((0 : C.X (n - 1)), d₁ + d₂) = (0, d₁) + (0, d₂) := Prod.ext (by simp) rfl
          rw [this, map_add, Prod.fst_add, map_add]
        map_smul' := fun r d ↦ by
          have : ((0 : C.X (n - 1)), r • d) = r • (0, d) := Prod.ext (by simp) rfl
          rw [this, map_smul, Prod.smul_fst, map_smul]; rfl }
  have hs_comm (n : ℤ) (p : M.X n) :
      (M.d (n + 1) n).hom ((s.hom n (n + 1)).hom p) +
        (s.hom (n - 1) n).hom ((M.d n (n - 1)).hom p) = p := by
    have hc := ConcreteCategory.congr_hom (s.comm n) p
    have hd1 : dNext n s.hom = M.d n (n - 1) ≫ s.hom (n - 1) n :=
      dNext_eq s.hom (show (ComplexShape.down ℤ).Rel n (n - 1) by simp)
    have hp1 : prevD n s.hom = s.hom n (n + 1) ≫ M.d (n + 1) n :=
      prevD_eq s.hom (show (ComplexShape.down ℤ).Rel (n + 1) n by simp)
    rw [hd1, hp1] at hc
    change p = (s.hom (n - 1) n).hom ((M.d n (n - 1)).hom p) +
      (M.d (n + 1) n).hom ((s.hom n (n + 1)).hom p) + 0 at hc
    rw [add_zero, add_comm] at hc
    exact hc.symm
  let g : D ⟶ C :=
    { f := g_f
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.down_Rel] at hij
        have hj : j = i - 1 := by omega
        subst hj
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro d
        have h1 := congrArg Prod.fst (hs_comm i (0, d))
        change (((mappingConeChain f).d (i + 1) i).hom (s_n i (0, d))).1 +
          ((s.hom (i - 1) i).hom (((mappingConeChain f).d i (i - 1)).hom (0, d))).1 = 0 at h1
        rw [mappingConeChain_d_apply f (rfl : i + 1 = i + 1),
          mappingConeChain_d_apply f (by omega : i - 1 + 1 = i)] at h1
        dsimp only at h1
        rw [map_zero, map_zero, neg_zero, zero_add] at h1
        have hi1 : i + 1 - 1 = i := by omega
        have hCval := ConcreteCategory.congr_hom (eqToHom_comp_d C (c := i - 1) hi1) (s_n i (0, d)).1
        change (C.d i (i - 1)).hom ((g_f i).hom d) = (C.d (i + 1 - 1) (i - 1)).hom (s_n i (0, d)).1 at hCval
        have hGval : (g_f (i - 1)).hom ((D.d i (i - 1)).hom d) =
            ((s.hom (i - 1) i).hom (0, (D.d i (i - 1)).hom d)).1 := by
          have heq : i - 1 + 1 = i := by omega
          have hseq := homotopy_comp_eqToHom s heq.symm (a := i - 1)
          have hv := ConcreteCategory.congr_hom hseq (0, (D.d i (i - 1)).hom d)
          change (eqToHom (congrArg M.X heq.symm)).hom ((s.hom (i - 1) i).hom (0, (D.d i (i - 1)).hom d)) =
            (s.hom (i - 1) (i - 1 + 1)).hom (0, (D.d i (i - 1)).hom d) at hv
          change (eqToHom (congrArg C.X (by omega : i - 1 + 1 - 1 = i - 1))).hom
            ((s.hom (i - 1) (i - 1 + 1)).hom (0, (D.d i (i - 1)).hom d)).1 = _
          rw [← hv]
          generalize (s.hom (i - 1) i).hom (0, (D.d i (i - 1)).hom d) = w
          have hgen : ∀ (a b : ℤ) (hab : a = b) (p : M.X b),
              (eqToHom (congrArg C.X (congrArg (· - 1) hab))).hom
                ((eqToHom (congrArg M.X hab.symm)).hom p).1 = p.1 := by
            rintro a _ rfl p; rfl
          exact hgen (i - 1 + 1) i heq w
        change (C.d i (i - 1)).hom ((g_f i).hom d) = (g_f (i - 1)).hom ((D.d i (i - 1)).hom d)
        rw [hGval, hCval]
        exact neg_add_eq_zero.mp h1 }
  -- Homotopy hD0 : Homotopy (𝟙 D) (g ≫ f) using γ_n(d) = (s_n n (0, d)).2 : D_n ⟶ D_{n+1}
  let γHom (i j : ℤ) : D.X i ⟶ D.X j :=
    if h : i + 1 = j then
      ModuleCat.ofHom
        { toFun := fun d ↦ (eqToHom (congrArg D.X h)).hom (s_n i (0, d)).2
          map_add' := fun d₁ d₂ ↦ by
            have : ((0 : C.X (i - 1)), d₁ + d₂) = (0, d₁) + (0, d₂) := Prod.ext (by simp) rfl
            rw [this, map_add, Prod.snd_add, map_add]
          map_smul' := fun r d ↦ by
            have : ((0 : C.X (i - 1)), r • d) = r • (0, d) := Prod.ext (by simp) rfl
            rw [this, map_smul, Prod.smul_snd, map_smul]; rfl }
    else 0
  let hD0 : Homotopy (𝟙 D) (g ≫ f) :=
    { hom := γHom
      zero := fun i j hij ↦ by
        simp only [ComplexShape.down_Rel] at hij
        simp [γHom, hij]
      comm := fun n ↦ by
        have hd1 : dNext n γHom = D.d n (n - 1) ≫ γHom (n - 1) n :=
          dNext_eq γHom (show (ComplexShape.down ℤ).Rel n (n - 1) by simp)
        have hp1 : prevD n γHom = γHom n (n + 1) ≫ D.d (n + 1) n :=
          prevD_eq γHom (show (ComplexShape.down ℤ).Rel (n + 1) n by simp)
        rw [hd1, hp1]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro d
        have h2 := congrArg Prod.snd (hs_comm n (0, d))
        change (((mappingConeChain f).d (n + 1) n).hom (s_n n (0, d))).2 +
          ((s.hom (n - 1) n).hom (((mappingConeChain f).d n (n - 1)).hom (0, d))).2 = d at h2
        rw [mappingConeChain_d_apply f (rfl : n + 1 = n + 1),
          mappingConeChain_d_apply f (by omega : n - 1 + 1 = n)] at h2
        dsimp only at h2
        rw [map_zero, map_zero, neg_zero, zero_add] at h2
        have hn1 : n + 1 - 1 = n := by omega
        have hfg : (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X hn1)).hom (s_n n (0, d)).1 =
            (f.f n).hom ((g_f n).hom d) := by
          have hcomp : f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X hn1) =
              eqToHom (congrArg C.X hn1) ≫ f.f n := by
            have := eqToHom_comp_f_comp_eqToHom f hn1
            simp
          exact ConcreteCategory.congr_hom hcomp (s_n n (0, d)).1
        have hγprev : (γHom (n - 1) n).hom ((D.d n (n - 1)).hom d) =
            ((s.hom (n - 1) n).hom (0, (D.d n (n - 1)).hom d)).2 := by
          have heq : n - 1 + 1 = n := by omega
          have hseq := homotopy_comp_eqToHom s heq.symm (a := n - 1)
          have hv := ConcreteCategory.congr_hom hseq (0, (D.d n (n - 1)).hom d)
          change (eqToHom (congrArg M.X heq.symm)).hom ((s.hom (n - 1) n).hom (0, (D.d n (n - 1)).hom d)) =
            (s.hom (n - 1) (n - 1 + 1)).hom (0, (D.d n (n - 1)).hom d) at hv
          have hγeq : (γHom (n - 1) n).hom ((D.d n (n - 1)).hom d) =
              (eqToHom (congrArg D.X heq)).hom
                ((s.hom (n - 1) (n - 1 + 1)).hom (0, (D.d n (n - 1)).hom d)).2 := by
            simp only [γHom, heq, ↓reduceDIte, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
            rfl
          rw [hγeq, ← hv]
          generalize (s.hom (n - 1) n).hom (0, (D.d n (n - 1)).hom d) = w
          have hgen : ∀ (a b : ℤ) (hab : a = b) (p : M.X b),
              (eqToHom (congrArg D.X hab)).hom ((eqToHom (congrArg M.X hab.symm)).hom p).2 = p.2 := by
            rintro a _ rfl p; rfl
          exact hgen (n - 1 + 1) n heq w
        have hγcurr : (D.d (n + 1) n).hom ((γHom n (n + 1)).hom d) =
            (D.d (n + 1) n).hom (s_n n (0, d)).2 := by
          simp [γHom]
        change d = (γHom (n - 1) n).hom ((D.d n (n - 1)).hom d) +
          (D.d (n + 1) n).hom ((γHom n (n + 1)).hom d) + (f.f n).hom ((g_f n).hom d)
        rw [hγprev, hγcurr, ← hfg]
        calc d = (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X hn1)).hom (s_n n (0, d)).1 +
              (D.d (n + 1) n).hom (s_n n (0, d)).2 +
              ((s.hom (n - 1) n).hom (0, (D.d n (n - 1)).hom d)).2 := h2.symm
          _ = _ := by abel }
  -- Homotopy hC0 : Homotopy (𝟙 C) (f ≫ g) using -α_n(c) = -(s_n (n+1) (c, 0)).1 : C_n ⟶ C_{n+1}
  let αHom (i j : ℤ) : C.X i ⟶ C.X j :=
    if h : i + 1 = j then
      ModuleCat.ofHom
        { toFun := fun c ↦
            -((eqToHom (congrArg C.X (by omega : i + 1 + 1 - 1 = j))).hom
              (s_n (i + 1) ((eqToHom (congrArg C.X (by omega : i = i + 1 - 1))).hom c, 0)).1)
          map_add' := fun c₁ c₂ ↦ by
            have : ((eqToHom (congrArg C.X (by omega : i = i + 1 - 1))).hom (c₁ + c₂), (0 : D.X (i + 1))) =
                ((eqToHom (congrArg C.X (by omega : i = i + 1 - 1))).hom c₁, 0) +
                ((eqToHom (congrArg C.X (by omega : i = i + 1 - 1))).hom c₂, 0) :=
              Prod.ext (map_add _ _ _) (by simp)
            rw [this, map_add, Prod.fst_add, map_add, neg_add]
          map_smul' := fun r c ↦ by
            have : ((eqToHom (congrArg C.X (by omega : i = i + 1 - 1))).hom (r • c), (0 : D.X (i + 1))) =
                r • ((eqToHom (congrArg C.X (by omega : i = i + 1 - 1))).hom c, 0) :=
              Prod.ext (map_smul _ _ _) (by simp)
            rw [this, map_smul, Prod.smul_fst, map_smul, smul_neg]; rfl }
    else 0
  let hC0 : Homotopy (𝟙 C) (f ≫ g) :=
    { hom := αHom
      zero := fun i j hij ↦ by
        simp only [ComplexShape.down_Rel] at hij
        simp [αHom, hij]
      comm := fun n ↦ by
        have hd1 : dNext n αHom = C.d n (n - 1) ≫ αHom (n - 1) n :=
          dNext_eq αHom (show (ComplexShape.down ℤ).Rel n (n - 1) by simp)
        have hp1 : prevD n αHom = αHom n (n + 1) ≫ C.d (n + 1) n :=
          prevD_eq αHom (show (ComplexShape.down ℤ).Rel (n + 1) n by simp)
        rw [hd1, hp1]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        have hn0 : n = n + 1 - 1 := by omega
        let c' : C.X (n + 1 - 1) := (eqToHom (congrArg C.X hn0)).hom c
        have h1 := congrArg Prod.fst (hs_comm (n + 1) (c', 0))
        change (((mappingConeChain f).d (n + 1 + 1) (n + 1)).hom (s_n (n + 1) (c', 0))).1 +
          ((s.hom (n + 1 - 1) (n + 1)).hom
            (((mappingConeChain f).d (n + 1) (n + 1 - 1)).hom (c', 0))).1 = c' at h1
        rw [mappingConeChain_d_apply f (rfl : n + 1 + 1 = n + 1 + 1),
          mappingConeChain_d_apply f (by omega : n + 1 - 1 + 1 = n + 1)] at h1
        dsimp only at h1
        rw [map_zero, add_zero] at h1
        have hsplit : (-(C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c',
              (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X (rfl : n + 1 - 1 = n + 1 - 1))).hom c') =
            (-(C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c', 0) +
            (0, (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X (rfl : n + 1 - 1 = n + 1 - 1))).hom c') :=
          Prod.ext (by simp) (by simp)
        have hspl : ((s.hom (n + 1 - 1) (n + 1)).hom
              (-(C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c',
                (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X (rfl : n + 1 - 1 = n + 1 - 1))).hom c')).1 =
            ((s.hom (n + 1 - 1) (n + 1)).hom
              (-(C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c', 0)).1 +
            ((s.hom (n + 1 - 1) (n + 1)).hom
              (0, (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X (rfl : n + 1 - 1 = n + 1 - 1))).hom c')).1 := by
          have h0 := congrArg (fun p : M.X (n + 1 - 1) ↦ ((s.hom (n + 1 - 1) (n + 1)).hom p).1) hsplit
          exact h0.trans (by rw [map_add, Prod.fst_add])
        rw [hspl] at h1
        have hBack := congrArg (eqToHom (congrArg C.X hn0.symm)).hom h1
        rw [map_add] at hBack
        have hc'back : (eqToHom (congrArg C.X hn0.symm)).hom c' = c := by
          dsimp only [c']
          have : eqToHom (congrArg C.X hn0) ≫ eqToHom (congrArg C.X hn0.symm) = 𝟙 _ := by simp
          exact ConcreteCategory.congr_hom this c
        rw [hc'back] at hBack
        -- Identify each of the three terms in hBack
        have hT1 : (C.d (n + 1) n).hom ((αHom n (n + 1)).hom c) =
            (eqToHom (congrArg C.X hn0.symm)).hom
              (-((C.d (n + 1 + 1 - 1) (n + 1 - 1)).hom (s_n (n + 1) (c', 0)).1)) := by
          have heq1 : n + 1 + 1 - 1 = n + 1 := by omega
          have hcomp : eqToHom (congrArg C.X heq1) ≫ C.d (n + 1) n =
              C.d (n + 1 + 1 - 1) (n + 1 - 1) ≫ eqToHom (congrArg C.X hn0.symm) := by
            rw [eqToHom_comp_d C heq1, d_comp_eqToHom C hn0.symm]
          have hval := ConcreteCategory.congr_hom hcomp (s_n (n + 1) (c', 0)).1
          change (C.d (n + 1) n).hom ((eqToHom (congrArg C.X heq1)).hom (s_n (n + 1) (c', 0)).1) =
            (eqToHom (congrArg C.X hn0.symm)).hom
              ((C.d (n + 1 + 1 - 1) (n + 1 - 1)).hom (s_n (n + 1) (c', 0)).1) at hval
          simp only [αHom, ↓reduceDIte, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, map_neg]
          exact congrArg Neg.neg hval
        have hT2 : (αHom (n - 1) n).hom ((C.d n (n - 1)).hom c) =
            (eqToHom (congrArg C.X hn0.symm)).hom
              ((s.hom (n + 1 - 1) (n + 1)).hom (-(C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c', 0)).1 := by
          have hn1 : n - 1 + 1 = n := by omega
          simp only [αHom, hn1, ↓reduceDIte, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
          have hpair : (-(C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c', (0 : D.X (n + 1 - 1))) =
              -((C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c', (0 : D.X (n + 1 - 1))) :=
            Prod.ext rfl (by simp)
          rw [hpair, map_neg, Prod.fst_neg, map_neg]
          apply congrArg Neg.neg
          have hCeq : (eqToHom (congrArg C.X (by omega : n - 1 = n - 1 + 1 - 1))).hom
                ((C.d n (n - 1)).hom c) =
              (eqToHom (congrArg C.X (by omega : n + 1 - 1 - 1 = n - 1 + 1 - 1))).hom
                ((C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c') := by
            have hdL := ConcreteCategory.congr_hom (d_comp_eqToHom C (by omega : n - 1 = n - 1 + 1 - 1)) c
            have hdR2 := ConcreteCategory.congr_hom (d_comp_eqToHom C (by omega : n + 1 - 1 - 1 = n - 1 + 1 - 1)) c'
            change (eqToHom (congrArg C.X (by omega : n - 1 = n - 1 + 1 - 1))).hom ((C.d n (n - 1)).hom c) =
              (C.d n (n - 1 + 1 - 1)).hom c at hdL
            change (eqToHom (congrArg C.X (by omega : n + 1 - 1 - 1 = n - 1 + 1 - 1))).hom
                ((C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c') =
              (C.d (n + 1 - 1) (n - 1 + 1 - 1)).hom c' at hdR2
            have hdR3 := ConcreteCategory.congr_hom (eqToHom_comp_d C hn0 (c := n - 1 + 1 - 1)) c
            change (C.d (n + 1 - 1) (n - 1 + 1 - 1)).hom c' = (C.d n (n - 1 + 1 - 1)).hom c at hdR3
            exact hdL.trans (hdR3.symm.trans hdR2.symm)
          rw [hCeq]
          generalize (C.d (n + 1 - 1) (n + 1 - 1 - 1)).hom c' = q
          have hgen : ∀ (a b c1 c2 : ℤ) (hab : a = b) (hbc : c1 = c2)
              (h1 : a - 1 = b - 1) (h2 : c1 - 1 = c2 - 1) (x : C.X (a - 1)),
              (eqToHom (congrArg C.X h2)).hom
                ((s.hom b c1).hom ((eqToHom (congrArg C.X h1)).hom x, 0)).1 =
              (eqToHom (congrArg C.X (by omega : c2 - 1 = c2 - 1))).hom
                ((s.hom a c2).hom (x, 0)).1 := by
            rintro a _ c1 _ rfl rfl _ _ x; rfl
          have hinst := hgen (n + 1 - 1) (n - 1 + 1) (n - 1 + 1 + 1) (n + 1)
            (by omega) (by omega) (by omega) (by omega) q
          have hEqR : (eqToHom (congrArg C.X (by omega : n - 1 + 1 + 1 - 1 = n))).hom
              ((s.hom (n - 1 + 1) (n - 1 + 1 + 1)).hom
                ((eqToHom (congrArg C.X (by omega : n + 1 - 1 - 1 = n - 1 + 1 - 1))).hom q, 0)).1 =
              (eqToHom (congrArg C.X hn0.symm)).hom
                ((eqToHom (congrArg C.X (by omega : n - 1 + 1 + 1 - 1 = n + 1 - 1))).hom
                  ((s.hom (n - 1 + 1) (n - 1 + 1 + 1)).hom
                    ((eqToHom (congrArg C.X (by omega : n + 1 - 1 - 1 = n - 1 + 1 - 1))).hom q, 0)).1) := by
            have : eqToHom (congrArg C.X (by omega : n - 1 + 1 + 1 - 1 = n + 1 - 1)) ≫
                eqToHom (congrArg C.X hn0.symm) =
                eqToHom (congrArg C.X (by omega : n - 1 + 1 + 1 - 1 = n)) := by simp
            exact (ConcreteCategory.congr_hom this _).symm
          change (eqToHom (congrArg C.X (by omega : n - 1 + 1 + 1 - 1 = n))).hom
              ((s.hom (n - 1 + 1) (n - 1 + 1 + 1)).hom
                ((eqToHom (congrArg C.X (by omega : n + 1 - 1 - 1 = n - 1 + 1 - 1))).hom q, 0)).1 = _
          rw [hEqR, hinst]; rfl
        have hT3 : (g_f n).hom ((f.f n).hom c) =
            (eqToHom (congrArg C.X hn0.symm)).hom
              ((s.hom (n + 1 - 1) (n + 1)).hom
                (0, (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X (rfl : n + 1 - 1 = n + 1 - 1))).hom c')).1 := by
          have hfEq : (f.f (n + 1 - 1) ≫ eqToHom (congrArg D.X (rfl : n + 1 - 1 = n + 1 - 1))).hom c' =
              (eqToHom (congrArg D.X hn0)).hom ((f.f n).hom c) := by
            simp only [eqToHom_refl, Category.comp_id]
            have h1 := ConcreteCategory.congr_hom (eqToHom_comp_f_comp_eqToHom f hn0) c
            change (eqToHom (congrArg D.X hn0.symm)).hom ((f.f (n + 1 - 1)).hom c') = (f.f n).hom c at h1
            have h2 := congrArg (eqToHom (congrArg D.X hn0)).hom h1
            have hcancel : eqToHom (congrArg D.X hn0.symm) ≫ eqToHom (congrArg D.X hn0) = 𝟙 _ := by simp
            exact (ConcreteCategory.congr_hom hcancel _).symm.trans h2
          rw [hfEq]
          generalize (f.f n).hom c = y
          have hgen2 : ∀ (a b : ℤ) (hab : a = b) (z : D.X b),
              (eqToHom (congrArg C.X (by omega : b + 1 - 1 = b))).hom
                ((s.hom b (b + 1)).hom (0, z)).1 =
              (eqToHom (congrArg C.X (by omega : b + 1 - 1 = b))).hom
                ((s.hom a (b + 1)).hom (0, (eqToHom (congrArg D.X hab.symm)).hom z)).1 := by
            rintro a _ rfl z; rfl
          exact hgen2 (n + 1 - 1) n hn0.symm y
        change c = (αHom (n - 1) n).hom ((C.d n (n - 1)).hom c) +
          (C.d (n + 1) n).hom ((αHom n (n + 1)).hom c) + (g_f n).hom ((f.f n).hom c)
        rw [hT1, hT2, hT3, ← hBack, map_add]; abel }
  exact ⟨g, ⟨hC0.symm⟩, ⟨hD0.symm⟩⟩

private theorem delta_one_comp_sigma_zero' :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
  ext i; fin_cases i; rfl

private theorem delta_zero_comp_sigma_zero' :
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
  ext i; fin_cases i; rfl

/-- Given a chain homotopy `h : Homotopy f g` between `f, g : C ⟶ D`, build the corresponding
1-simplex `Δ[1] ⟶ mappingSimplicialSet C D` connecting `g` (at vertex `0`) to `f` (at vertex `1`). -/
private def mappingEdgeOfHomotopy {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} {f g : C ⟶ D} (h : Homotopy f g) :
    Δ[1] ⟶ mappingSimplicialSet C D :=
  let A := mappingSimplicialAbelianGroup C D
  let w := mooreBoundaryWitnessOfHomotopy h
  let v₀ := (vertexAddEquivHom C D).symm g
  let x₁ : (mappingSimplicialSet C D) _⦋1⦌ :=
    (AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
      (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀
  SSet.yonedaEquiv.symm x₁

private theorem yonedaEquiv_stdSimplex_δ_comp {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (x : X _⦋n + 1⦌) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm x) =
      X.map (SimplexCategory.δ i).op x := by
  have h := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm x).naturality (SimplexCategory.δ i).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  have harg : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.δ i).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ i) := by
    apply SSet.stdSimplex.objEquiv.injective
    change SimplexCategory.δ i ≫ 𝟙 ⦋n + 1⦌ = 𝟙 ⦋n⦌ ≫ SimplexCategory.δ i
    rw [Category.comp_id, Category.id_comp]
  rw [SSet.yonedaEquiv_comp, ← harg]
  have hx : (SSet.yonedaEquiv.symm x).app (op ⦋n + 1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = x := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x) = x
    exact Equiv.apply_symm_apply _ _
  exact h.trans (congrArg (X.map (SimplexCategory.δ i).op) hx)

private theorem mappingEdgeOfHomotopy_vertex0 {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} {f g : C ⟶ D} (h : Homotopy f g) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    SSet.stdSimplex.δ (1 : Fin 2) ≫ mappingEdgeOfHomotopy h =
      CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ eHomEquiv SSet.{u} g := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let A := mappingSimplicialAbelianGroup C D
  let w := mooreBoundaryWitnessOfHomotopy h
  let v₀ := (vertexAddEquivHom C D).symm g
  apply SSet.yonedaEquiv.injective
  have hY : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ mappingEdgeOfHomotopy h) =
      (mappingSimplicialSet C D).map (SimplexCategory.δ (1 : Fin 2)).op
        ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
          (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) :=
    yonedaEquiv_stdSimplex_δ_comp (1 : Fin 2) _
  have hL : (mappingSimplicialSet C D).map (SimplexCategory.δ (1 : Fin 2)).op
      ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
        (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = v₀ := by
    change (A.δ (1 : Fin 2)).hom ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
      (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = v₀
    rw [map_add]
    have hkerEq : AlgebraicTopology.NormalizedMooreComplex.objX A 1 =
        kernelSubobject (A.δ (1 : Fin 2)) := by
      dsimp only [AlgebraicTopology.NormalizedMooreComplex.objX]
      have hfin : (Finset.univ : Finset (Fin 1)) = {0} := by decide
      rw [hfin, Finset.inf_singleton]; rfl
    have hw1 : (A.δ (1 : Fin 2)).hom ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w) = 0 :=
      ConcreteCategory.congr_hom
        (show (AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow ≫ A.δ (1 : Fin 2) = 0 by
          rw [hkerEq]; exact kernelSubobject_arrow_comp _) w
    have hσ1 : (A.δ (1 : Fin 2)).hom ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = v₀ := by
      change (A.map (SimplexCategory.δ (1 : Fin 2)).op).hom
        ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = v₀
      rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, delta_one_comp_sigma_zero',
        op_id, A.map_id]; rfl
    rw [hw1, zero_add, hσ1]
  have hR : SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
      eHomEquiv SSet.{u} g) = v₀ := by
    change (eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit = v₀
    exact (SSet.unitHomEquiv (mappingSimplicialSet C D)).apply_symm_apply v₀
  exact hY.trans (hL.trans hR.symm)

private theorem mappingEdgeOfHomotopy_vertex1 {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} {f g : C ⟶ D} (h : Homotopy f g) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    SSet.stdSimplex.δ (0 : Fin 2) ≫ mappingEdgeOfHomotopy h =
      CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ eHomEquiv SSet.{u} f := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let A := mappingSimplicialAbelianGroup C D
  let w := mooreBoundaryWitnessOfHomotopy h
  let v₀ := (vertexAddEquivHom C D).symm g
  apply SSet.yonedaEquiv.injective
  have hY : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ mappingEdgeOfHomotopy h) =
      (mappingSimplicialSet C D).map (SimplexCategory.δ (0 : Fin 2)).op
        ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
          (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) :=
    yonedaEquiv_stdSimplex_δ_comp (0 : Fin 2) _
  have hL : (mappingSimplicialSet C D).map (SimplexCategory.δ (0 : Fin 2)).op
      ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
        (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = (vertexAddEquivHom C D).symm f := by
    change (A.δ (0 : Fin 2)).hom ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w +
      (A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = _
    rw [map_add]
    have hw0 : (A.δ (0 : Fin 2)).hom ((AlgebraicTopology.NormalizedMooreComplex.objX A 1).arrow.hom w) =
        (vertexAddEquivHom C D).symm f - v₀ := by
      have h1 := ConcreteCategory.congr_hom (mooreBoundaryToVertices_eq_δ₀ C D) w
      exact h1.symm.trans (mooreBoundaryToVertices_witnessOfHomotopy h)
    have hσ0 : (A.δ (0 : Fin 2)).hom ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = v₀ := by
      change (A.map (SimplexCategory.δ (0 : Fin 2)).op).hom
        ((A.map (SimplexCategory.σ (0 : Fin 1)).op).hom v₀) = v₀
      rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, delta_zero_comp_sigma_zero',
        op_id, A.map_id]; rfl
    rw [hw0, hσ0, sub_add_cancel]
  have hR : SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
      eHomEquiv SSet.{u} f) = (vertexAddEquivHom C D).symm f := by
    change (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit = _
    exact (SSet.unitHomEquiv (mappingSimplicialSet C D)).apply_symm_apply _
  exact hY.trans (hL.trans hR.symm)

/-- A chain homotopy `f ∼ g` induces a simplicial homotopy between `mappingSimplicialSetPrecomp g W`
and `mappingSimplicialSetPrecomp f W`. -/
private def simplicialHomotopy_precomp {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} {f g : C ⟶ D} (h : Homotopy f g)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    SSet.Homotopy (mappingSimplicialSetPrecomp g W) (mappingSimplicialSetPrecomp f W) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let H : mappingSimplicialSet D W ⊗ Δ[1] ⟶ mappingSimplicialSet C W :=
    (β_ (mappingSimplicialSet D W) Δ[1]).hom ≫
      (mappingEdgeOfHomotopy h ⊗ₘ 𝟙 (mappingSimplicialSet D W)) ≫ eComp SSet.{u} C D W
  refine simplicialHomotopyOfCylinder H ?_ ?_
  · rw [← eHomWhiskerRight_eq_mappingSimplicialSetPrecomp g W]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (mappingEdgeOfHomotopy_vertex0 h) d)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    change (eComp SSet.{u} C D W).app d
        ((mappingEdgeOfHomotopy h).app d (SSet.ι₀.app d x).2, (SSet.ι₀.app d x).1) =
      (eComp SSet.{u} C D W).app d ((eHomEquiv SSet.{u} g).app d PUnit.unit, x)
    have hx2 : (SSet.ι₀.app d x).2 =
        (SSet.stdSimplex.δ (1 : Fin 2)).app d
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
      apply SSet.stdSimplex.objEquiv.injective; ext i; rfl
    have hx1 : (SSet.ι₀.app d x).1 = x := rfl
    rw [hx1, hx2]
    exact congrArg (fun a ↦ (eComp SSet.{u} C D W).app d (a, x)) hv
  · rw [← eHomWhiskerRight_eq_mappingSimplicialSetPrecomp f W]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (mappingEdgeOfHomotopy_vertex1 h) d)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    change (eComp SSet.{u} C D W).app d
        ((mappingEdgeOfHomotopy h).app d (SSet.ι₁.app d x).2, (SSet.ι₁.app d x).1) =
      (eComp SSet.{u} C D W).app d ((eHomEquiv SSet.{u} f).app d PUnit.unit, x)
    have hx2 : (SSet.ι₁.app d x).2 =
        (SSet.stdSimplex.δ (0 : Fin 2)).app d
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
      apply SSet.stdSimplex.objEquiv.injective; ext i; rfl
    have hx1 : (SSet.ι₁.app d x).1 = x := rfl
    rw [hx1, hx2]
    exact congrArg (fun a ↦ (eComp SSet.{u} C D W).app d (a, x)) hv

/-- A chain homotopy `f ∼ g` induces a simplicial homotopy between `mappingSimplicialSetPostcomp W g`
and `mappingSimplicialSetPostcomp W f`. -/
private def simplicialHomotopy_postcomp {k : Type u} [Field k]
    (W : ChainComplex (ModuleCat.{u} k) ℤ)
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} {f g : C ⟶ D} (h : Homotopy f g) :
    SSet.Homotopy (mappingSimplicialSetPostcomp W g) (mappingSimplicialSetPostcomp W f) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let H : mappingSimplicialSet W C ⊗ Δ[1] ⟶ mappingSimplicialSet W D :=
    (𝟙 (mappingSimplicialSet W C) ⊗ₘ mappingEdgeOfHomotopy h) ≫ eComp SSet.{u} W C D
  refine simplicialHomotopyOfCylinder H ?_ ?_
  · rw [← eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp W g]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (mappingEdgeOfHomotopy_vertex0 h) d)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    change (eComp SSet.{u} W C D).app d
        ((SSet.ι₀.app d x).1, (mappingEdgeOfHomotopy h).app d (SSet.ι₀.app d x).2) =
      (eComp SSet.{u} W C D).app d (x, (eHomEquiv SSet.{u} g).app d PUnit.unit)
    have hx2 : (SSet.ι₀.app d x).2 =
        (SSet.stdSimplex.δ (1 : Fin 2)).app d
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
      apply SSet.stdSimplex.objEquiv.injective; ext i; rfl
    have hx1 : (SSet.ι₀.app d x).1 = x := rfl
    rw [hx1, hx2]
    exact congrArg (fun a ↦ (eComp SSet.{u} W C D).app d (x, a)) hv
  · rw [← eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp W f]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (mappingEdgeOfHomotopy_vertex1 h) d)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    change (eComp SSet.{u} W C D).app d
        ((SSet.ι₁.app d x).1, (mappingEdgeOfHomotopy h).app d (SSet.ι₁.app d x).2) =
      (eComp SSet.{u} W C D).app d (x, (eHomEquiv SSet.{u} f).app d PUnit.unit)
    have hx2 : (SSet.ι₁.app d x).2 =
        (SSet.stdSimplex.δ (0 : Fin 2)).app d
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
      apply SSet.stdSimplex.objEquiv.injective; ext i; rfl
    have hx1 : (SSet.ι₁.app d x).1 = x := rfl
    rw [hx1, hx2]
    exact congrArg (fun a ↦ (eComp SSet.{u} W C D).app d (x, a)) hv

/-- Over a field `k`, any quasi-isomorphism `f : C ⟶ D` induces a Kan–Quillen weak equivalence
`mappingSimplicialSetPrecomp f W : mappingSimplicialSet D W ⟶ mappingSimplicialSet C W`. -/
theorem weakEquivalence_mappingSimplicialSetPrecomp_of_quasiIso {k : Type u} [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D) (hf : QuasiIso f)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    WeakEquivalence (mappingSimplicialSetPrecomp f W) := by
  obtain ⟨g, ⟨hfg⟩, ⟨hgf⟩⟩ := exists_homotopyEquiv_of_quasiIso f hf
  rw [weakEquivalence_iff]
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  refine ⟨mappingSimplicialSetPrecomp g W, ?_, ?_⟩
  · have h1 : mappingSimplicialSetPrecomp f W ≫ mappingSimplicialSetPrecomp g W =
        mappingSimplicialSetPrecomp (g ≫ f) W := by
      dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
      rw [← Functor.whiskerRight_comp, mappingSimplicialPrecomp_comp]
    have h2 : mappingSimplicialSetPrecomp (𝟙 D) W = 𝟙 (mappingSimplicialSet D W) := by
      dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
      rw [mappingSimplicialPrecomp_id, Functor.whiskerRight_id']
    rw [h1, ← h2]
    exact ⟨simplicialHomotopy_precomp hgf.symm W⟩
  · have h1 : mappingSimplicialSetPrecomp g W ≫ mappingSimplicialSetPrecomp f W =
        mappingSimplicialSetPrecomp (f ≫ g) W := by
      dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
      rw [← Functor.whiskerRight_comp, mappingSimplicialPrecomp_comp]
    have h2 : mappingSimplicialSetPrecomp (𝟙 C) W = 𝟙 (mappingSimplicialSet C W) := by
      dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
      rw [mappingSimplicialPrecomp_id, Functor.whiskerRight_id']
    rw [h1, ← h2]
    exact ⟨simplicialHomotopy_precomp hfg.symm W⟩

/-- Over a field `k`, any quasi-isomorphism `g : C ⟶ D` induces a Kan–Quillen weak equivalence
`mappingSimplicialSetPostcomp W g : mappingSimplicialSet W C ⟶ mappingSimplicialSet W D`. -/
theorem weakEquivalence_mappingSimplicialSetPostcomp_of_quasiIso {k : Type u} [Field k]
    (W : ChainComplex (ModuleCat.{u} k) ℤ)
    {C D : ChainComplex (ModuleCat.{u} k) ℤ} (g : C ⟶ D) (hg : QuasiIso g) :
    WeakEquivalence (mappingSimplicialSetPostcomp W g) := by
  obtain ⟨f, ⟨hgf⟩, ⟨hfg⟩⟩ := exists_homotopyEquiv_of_quasiIso g hg
  rw [weakEquivalence_iff]
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  refine ⟨mappingSimplicialSetPostcomp W f, ?_, ?_⟩
  · have h1 : mappingSimplicialSetPostcomp W g ≫ mappingSimplicialSetPostcomp W f =
        mappingSimplicialSetPostcomp W (g ≫ f) := by
      dsimp only [mappingSimplicialSetPostcomp, mappingSimplicialSet]
      rw [← Functor.whiskerRight_comp, mappingSimplicialPostcomp_comp]
    have h2 : mappingSimplicialSetPostcomp W (𝟙 C) = 𝟙 (mappingSimplicialSet W C) := by
      dsimp only [mappingSimplicialSetPostcomp, mappingSimplicialSet]
      rw [mappingSimplicialPostcomp_id, Functor.whiskerRight_id']
    rw [h1, ← h2]
    exact ⟨simplicialHomotopy_postcomp W hgf.symm⟩
  · have h1 : mappingSimplicialSetPostcomp W f ≫ mappingSimplicialSetPostcomp W g =
        mappingSimplicialSetPostcomp W (f ≫ g) := by
      dsimp only [mappingSimplicialSetPostcomp, mappingSimplicialSet]
      rw [← Functor.whiskerRight_comp, mappingSimplicialPostcomp_comp]
    have h2 : mappingSimplicialSetPostcomp W (𝟙 D) = 𝟙 (mappingSimplicialSet W D) := by
      dsimp only [mappingSimplicialSetPostcomp, mappingSimplicialSet]
      rw [mappingSimplicialPostcomp_id, Functor.whiskerRight_id']
    rw [h1, ← h2]
    exact ⟨simplicialHomotopy_postcomp W hfg.symm⟩

/-! #### Part 5.2: Kan fibration criterion for Dold–Kan `Γ` -/

/-- Pure simplicial-abelian horn-lifting step: given a morphism `p : GA ⟶ GB` in
`SimplicialObject AddCommGrpCat.{u}` and a horn-lifting square where the target simplex `b` already
admits some lift `aLift` in `GA_{r+1}`, the square admits a horn-compatible lift by filling the
difference horn in the simplicial abelian group `ker(p)`. -/
private theorem hasLift_simplicialAbelian_horn_of_simplexLift
    {GA GB : SimplicialObject AddCommGrpCat.{u}} (p : GA ⟶ GB)
    {r : ℕ} {i : Fin (r + 2)}
    {h : (Λ[r + 1, i] : SSet.{u}) ⟶ (GA ⋙ forget AddCommGrpCat.{u})}
    {b : Δ[r + 1] ⟶ (GB ⋙ forget AddCommGrpCat.{u})}
    (hsq : CommSq h (Λ[r + 1, i] : (Δ[r + 1] : SSet.{u}).Subcomplex).ι
      (Functor.whiskerRight p (forget AddCommGrpCat.{u})) b)
    (aLift : GA.obj (op ⦋r + 1⦌))
    (haLift : (p.app (op ⦋r + 1⦌)).hom aLift = SSet.yonedaEquiv b) :
    hsq.HasLift := by
  let pS : (GA ⋙ forget AddCommGrpCat.{u}) ⟶ (GB ⋙ forget AddCommGrpCat.{u}) :=
    Functor.whiskerRight p (forget AddCommGrpCat.{u})
  let K : SSet.{u} :=
    { obj := fun d ↦ AddMonoidHom.ker (p.app d).hom
      map := fun {d₁ d₂} θ ↦ ↾fun x ↦ ⟨(GA.map θ).hom x.1, by
        rw [AddMonoidHom.mem_ker]
        have hnat := ConcreteCategory.congr_hom (p.naturality θ) x.1
        change (p.app d₂).hom ((GA.map θ).hom x.1) = (GB.map θ).hom ((p.app d₁).hom x.1) at hnat
        rw [hnat, x.2, map_zero]⟩
      map_id := fun d ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
        change (GA.map (𝟙 d)).hom x.1 = x.1; rw [GA.map_id]; rfl
      map_comp := fun θ₁ θ₂ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
        change (GA.map (θ₁ ≫ θ₂)).hom x.1 = (GA.map θ₂).hom ((GA.map θ₁).hom x.1)
        rw [GA.map_comp]; rfl }
  have hKKan : K.KanComplex := by
    let : ∀ d : SimplexCategoryᵒᵖ, AddGroup (K.obj d) := fun d ↦
      (inferInstance : AddCommGroup (AddMonoidHom.ker (p.app d).hom)).toAddGroup
    refine SSet.kanComplex_of_map_add (fun {m n} θ x y ↦ ?_)
    apply Subtype.ext
    exact (GA.map θ).hom.map_add x.1 y.1
  let aLiftMap : Δ[r + 1] ⟶ (GA ⋙ forget AddCommGrpCat.{u}) := SSet.yonedaEquiv.symm aLift
  have haLiftMap_p : aLiftMap ≫ pS = b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change (p.app (op ⦋r + 1⦌)).hom (SSet.yonedaEquiv aLiftMap) = SSet.yonedaEquiv b
    dsimp only [aLiftMap]
    rw [Equiv.apply_symm_apply]
    exact haLift
  let hKer : (Λ[r + 1, i] : SSet.{u}) ⟶ K :=
    { app := fun d ↦ ↾fun x ↦
        let hx : GA.obj d := h.app d x
        let ha : GA.obj d := aLiftMap.app d x.1
        ⟨hx - ha, by
          rw [AddMonoidHom.mem_ker, map_sub]
          have h1 : (p.app d).hom hx = b.app d x.1 :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hsq.w d) x
          have h2 : (p.app d).hom ha = b.app d x.1 :=
            ConcreteCategory.congr_hom (NatTrans.congr_app haLiftMap_p d) x.1
          rw [h1, h2, sub_self]⟩
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
        let hx : GA.obj d₁ := h.app d₁ x
        let ha : GA.obj d₁ := aLiftMap.app d₁ x.1
        change (h.app d₂ ((Λ[r + 1, i] : SSet.{u}).map θ x) : GA.obj d₂) -
            (aLiftMap.app d₂ ((Δ[r + 1] : SSet.{u}).map θ x.1) : GA.obj d₂) =
          (GA.map θ).hom (hx - ha)
        rw [map_sub]
        have h1 : h.app d₂ ((Λ[r + 1, i] : SSet.{u}).map θ x) = (GA.map θ).hom hx :=
          ConcreteCategory.congr_hom (h.naturality θ) x
        have h2 : aLiftMap.app d₂ ((Δ[r + 1] : SSet.{u}).map θ x.1) = (GA.map θ).hom ha :=
          ConcreteCategory.congr_hom (aLiftMap.naturality θ) x.1
        exact congrArg₂ Sub.sub h1 h2 }
  obtain ⟨zMap, hzMap⟩ := hKKan.hornFilling hKer
  let zSimp : K.obj (op ⦋r + 1⦌) := SSet.yonedaEquiv zMap
  let lMap : Δ[r + 1] ⟶ (GA ⋙ forget AddCommGrpCat.{u}) :=
    SSet.yonedaEquiv.symm (aLift + zSimp.1)
  refine ⟨⟨lMap, ?_, ?_⟩⟩
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    let lx : GA.obj d := lMap.app d x.1
    let ax : GA.obj d := aLiftMap.app d x.1
    let hx : GA.obj d := h.app d x
    have hadd : lx = ax + (zMap.app d x.1).1 := by
      have harg : (Δ[r + 1] : SSet.{u}).map (SSet.stdSimplex.objEquiv x.1).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌)) = x.1 := by
        apply SSet.stdSimplex.objEquiv.injective
        change SSet.stdSimplex.objEquiv x.1 ≫ 𝟙 ⦋r + 1⦌ = SSet.stdSimplex.objEquiv x.1
        exact Category.comp_id _
      have hl : lx = (GA.map (SSet.stdSimplex.objEquiv x.1).op).hom (SSet.yonedaEquiv lMap) := by
        have h0 := ConcreteCategory.congr_hom (lMap.naturality (SSet.stdSimplex.objEquiv x.1).op)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌))
        change lMap.app d ((Δ[r + 1] : SSet.{u}).map (SSet.stdSimplex.objEquiv x.1).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌))) = _ at h0
        rwa [harg] at h0
      have ha : ax = (GA.map (SSet.stdSimplex.objEquiv x.1).op).hom (SSet.yonedaEquiv aLiftMap) := by
        have h0 := ConcreteCategory.congr_hom (aLiftMap.naturality (SSet.stdSimplex.objEquiv x.1).op)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌))
        change aLiftMap.app d ((Δ[r + 1] : SSet.{u}).map (SSet.stdSimplex.objEquiv x.1).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌))) = _ at h0
        rwa [harg] at h0
      have hz : (zMap.app d x.1).1 =
          (GA.map (SSet.stdSimplex.objEquiv x.1).op).hom zSimp.1 := by
        have h0 := congrArg Subtype.val (ConcreteCategory.congr_hom
          (zMap.naturality (SSet.stdSimplex.objEquiv x.1).op)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌)))
        change (zMap.app d ((Δ[r + 1] : SSet.{u}).map (SSet.stdSimplex.objEquiv x.1).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌)))).1 = _ at h0
        rwa [harg] at h0
      rw [hl, ha, hz]
      dsimp only [lMap, aLiftMap]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_add]
    change lx = hx
    rw [hadd]
    have hzk : (zMap.app d x.1).1 = hx - ax :=
      congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hzMap d) x).symm
    rw [hzk, add_sub_cancel]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change (p.app (op ⦋r + 1⦌)).hom (SSet.yonedaEquiv lMap) = SSet.yonedaEquiv b
    dsimp only [lMap]
    rw [Equiv.apply_symm_apply, map_add, haLift, zSimp.2, add_zero]

private theorem splitting_ι_zero_comp_e {B : ChainComplex AddCommGrpCat.{u} ℕ}
    {Δ₀ Δ : SimplexCategory} (e : Δ₀ ⟶ Δ) (h : Δ = ⦋0⦌) :
    eqToHom (congrArg (fun d : SimplexCategory ↦ B.X d.len) h) ≫
      (AlgebraicTopology.DoldKan.Γ₀.splitting B).ι 0 ≫
      (AlgebraicTopology.DoldKan.Γ₀.obj B).map (e ≫ eqToHom h).op =
      (AlgebraicTopology.DoldKan.Γ₀.splitting B).ι Δ.len ≫
        (AlgebraicTopology.DoldKan.Γ₀.obj B).map e.op := by
  subst h
  change 𝟙 _ ≫ (AlgebraicTopology.DoldKan.Γ₀.splitting B).ι 0 ≫
    (AlgebraicTopology.DoldKan.Γ₀.obj B).map (e ≫ 𝟙 _).op = _
  rw [Category.id_comp, Category.comp_id]

private theorem addCommChain_eqToHom_comp_f {A B : ChainComplex AddCommGrpCat.{u} ℕ}
    (f : A ⟶ B) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg A.X h.symm) ≫ f.f a = f.f b ≫ eqToHom (congrArg B.X h.symm) := by
  subst h; simp

/-- A morphism `f : A ⟶ B` in `ChainComplex AddCommGrpCat.{u} ℕ` that is surjective in all positive
degrees `p ≥ 1` induces a Kan fibration `DoldKan.Γ.map f ⋙ forget` in `SSet.{u}`. -/
private theorem fibration_doldKan_gamma_map {A B : ChainComplex AddCommGrpCat.{u} ℕ}
    (f : A ⟶ B) (hf : ∀ p : ℕ, Function.Surjective (f.f (p + 1)).hom) :
    Fibration (Functor.whiskerRight (CategoryTheory.Abelian.DoldKan.Γ.map f)
      (forget AddCommGrpCat.{u})) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  rintro _ _ _ hJ
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hJ
  obtain ⟨r, ⟨i⟩⟩ := hJ
  constructor
  intro h b hsq
  let GA := AlgebraicTopology.DoldKan.Γ₀.obj A
  let GB := AlgebraicTopology.DoldKan.Γ₀.obj B
  let p : GA ⟶ GB := AlgebraicTopology.DoldKan.Γ₀.map f
  -- Step 1: Decompose b_simp ∈ (GB)_{r+1} as s_const(b_0) + p(a₁) using the Γ₀ splitting.
  let bSimp : GB.obj (op ⦋r + 1⦌) := SSet.yonedaEquiv b
  let π0 : ⦋r + 1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋r + 1⦌ ⦋0⦌ 0
  have hdecomp : ∃ (b₀ : GB.obj (op ⦋0⦌)) (a₁ : GA.obj (op ⦋r + 1⦌)),
      bSimp = (GB.map π0.op).hom b₀ + (p.app (op ⦋r + 1⦌)).hom a₁ := by
    let S : AddSubgroup (GB.obj (op ⦋r + 1⦌)) :=
      (GB.map π0.op).hom.range ⊔ (p.app (op ⦋r + 1⦌)).hom.range
    suffices hmem : bSimp ∈ S by
      rw [AddSubgroup.mem_sup] at hmem
      obtain ⟨_, ⟨b₀, rfl⟩, _, ⟨a₁, rfl⟩, heq⟩ := hmem
      exact ⟨b₀, a₁, heq.symm⟩
    let Q := AddCommGrpCat.of (GB.obj (op ⦋r + 1⦌) ⧸ S)
    let q : GB.obj (op ⦋r + 1⦌) ⟶ Q := AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)
    have hq0 : q = 0 := by
      apply (AlgebraicTopology.DoldKan.Γ₀.splitting B).hom_ext'
      intro idx
      rw [comp_zero]
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      let yB : GB.obj (op ⦋r + 1⦌) :=
        (((AlgebraicTopology.DoldKan.Γ₀.splitting B).cofan (op ⦋r + 1⦌)).inj idx).hom x
      change QuotientAddGroup.mk' S yB = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      cases hlen : idx.1.unop.len with
      | zero =>
        apply AddSubgroup.mem_sup_left
        have hΔ : idx.1.unop = ⦋0⦌ := SimplexCategory.ext hlen
        have heq : idx.e ≫ eqToHom hΔ = π0 := Subsingleton.elim _ _
        refine ⟨((AlgebraicTopology.DoldKan.Γ₀.splitting B).ι 0).hom
          ((eqToHom (congrArg (fun d : SimplexCategory ↦ B.X d.len) hΔ)).hom x), ?_⟩
        have hcomp : eqToHom (congrArg (fun d : SimplexCategory ↦ B.X d.len) hΔ) ≫
            (AlgebraicTopology.DoldKan.Γ₀.splitting B).ι 0 ≫ GB.map π0.op =
            ((AlgebraicTopology.DoldKan.Γ₀.splitting B).cofan (op ⦋r + 1⦌)).inj idx := by
          rw [← heq]
          exact splitting_ι_zero_comp_e idx.e hΔ
        exact ConcreteCategory.congr_hom hcomp x
      | succ m =>
        apply AddSubgroup.mem_sup_right
        obtain ⟨y, hy⟩ := hf m ((eqToHom (congrArg B.X hlen)).hom x)
        refine ⟨(((AlgebraicTopology.DoldKan.Γ₀.splitting A).cofan (op ⦋r + 1⦌)).inj idx).hom
          ((eqToHom (congrArg A.X hlen.symm)).hom y), ?_⟩
        have hnat : ((AlgebraicTopology.DoldKan.Γ₀.splitting A).cofan (op ⦋r + 1⦌)).inj idx ≫
            p.app (op ⦋r + 1⦌) =
            f.f idx.1.unop.len ≫
              ((AlgebraicTopology.DoldKan.Γ₀.splitting B).cofan (op ⦋r + 1⦌)).inj idx :=
          (AlgebraicTopology.DoldKan.Γ₀.splitting A).ι_desc (op ⦋r + 1⦌)
            (fun idx' ↦ f.f idx'.1.unop.len ≫
              ((AlgebraicTopology.DoldKan.Γ₀.splitting B).cofan (op ⦋r + 1⦌)).inj idx') idx
        have hval := ConcreteCategory.congr_hom hnat ((eqToHom (congrArg A.X hlen.symm)).hom y)
        change (p.app (op ⦋r + 1⦌)).hom
          ((((AlgebraicTopology.DoldKan.Γ₀.splitting A).cofan (op ⦋r + 1⦌)).inj idx).hom
            ((eqToHom (congrArg A.X hlen.symm)).hom y)) =
          (((AlgebraicTopology.DoldKan.Γ₀.splitting B).cofan (op ⦋r + 1⦌)).inj idx).hom
            ((f.f idx.1.unop.len).hom ((eqToHom (congrArg A.X hlen.symm)).hom y)) at hval
        rw [hval]
        have hfEq : (f.f idx.1.unop.len).hom ((eqToHom (congrArg A.X hlen.symm)).hom y) = x := by
          have hv := ConcreteCategory.congr_hom (addCommChain_eqToHom_comp_f f hlen) y
          change (f.f idx.1.unop.len).hom ((eqToHom (congrArg A.X hlen.symm)).hom y) =
            (eqToHom (congrArg B.X hlen.symm)).hom ((f.f (m + 1)).hom y) at hv
          rw [hv, hy]
          have : eqToHom (congrArg B.X hlen) ≫ eqToHom (congrArg B.X hlen.symm) = 𝟙 _ := by simp
          exact ConcreteCategory.congr_hom this x
        rw [hfEq]
    have hqval : (QuotientAddGroup.mk' S) bSimp = 0 := by
      change q.hom bSimp = 0; rw [hq0]; rfl
    exact (QuotientAddGroup.eq_zero_iff bSimp).mp hqval
  obtain ⟨b₀, a₁, hbdecomp⟩ := hdecomp
  -- Step 2: Evaluate at horn vertex i ∈ Λ[r + 1, i] to lift b₀ into A_0.
  let v : ⦋0⦌ ⟶ ⦋r + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋r + 1⦌ i
  have hv_mem : SSet.stdSimplex.objEquiv.symm v ∈
      (Λ[r + 1, i] : (Δ[r + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    obtain ⟨j, hj⟩ : ∃ j : Fin (r + 2), j ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨1, by rw [hi0]; exact Fin.zero_ne_one.symm⟩
      · exact ⟨0, Ne.symm hi0⟩
    refine ⟨j, hj, ?_⟩
    rintro ⟨a, ha⟩
    exact hj ha.symm
  let hv0 : GA.obj (op ⦋0⦌) := h.app (op ⦋0⦌) ⟨SSet.stdSimplex.objEquiv.symm v, hv_mem⟩
  have hphv0 : (p.app (op ⦋0⦌)).hom hv0 = (GB.map v.op).hom bSimp := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hsq.w (op ⦋0⦌))
      ⟨SSet.stdSimplex.objEquiv.symm v, hv_mem⟩
    change (p.app (op ⦋0⦌)).hom hv0 = b.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm v) at h1
    rw [h1]
    have hbmap := ConcreteCategory.congr_hom (b.naturality v.op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌))
    change b.app (op ⦋0⦌) ((Δ[r + 1] : SSet.{u}).map v.op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌))) = (GB.map v.op).hom bSimp at hbmap
    have harg0 : (Δ[r + 1] : SSet.{u}).map v.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌)) =
        SSet.stdSimplex.objEquiv.symm v := by
      apply SSet.stdSimplex.objEquiv.injective
      change v ≫ 𝟙 ⦋r + 1⦌ = v
      exact Category.comp_id v
    rwa [harg0] at hbmap
  have hvπ : v ≫ π0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  have hb0_eq : (p.app (op ⦋0⦌)).hom (hv0 - (GA.map v.op).hom a₁) = b₀ := by
    rw [map_sub, hphv0, hbdecomp, map_add]
    have h1 : (GB.map v.op).hom ((GB.map π0.op).hom b₀) = b₀ := by
      rw [← ConcreteCategory.comp_apply, ← GB.map_comp, ← op_comp, hvπ, op_id, GB.map_id]; rfl
    have h2 : (GB.map v.op).hom ((p.app (op ⦋r + 1⦌)).hom a₁) =
        (p.app (op ⦋0⦌)).hom ((GA.map v.op).hom a₁) := by
      have hn := ConcreteCategory.congr_hom (p.naturality v.op) a₁
      exact hn.symm
    rw [h1, h2, add_sub_cancel_right]
  let aLift : GA.obj (op ⦋r + 1⦌) := (GA.map π0.op).hom (hv0 - (GA.map v.op).hom a₁) + a₁
  have haLift : (p.app (op ⦋r + 1⦌)).hom aLift = bSimp := by
    dsimp only [aLift]
    rw [map_add]
    have hnat : (p.app (op ⦋r + 1⦌)).hom ((GA.map π0.op).hom (hv0 - (GA.map v.op).hom a₁)) =
        (GB.map π0.op).hom ((p.app (op ⦋0⦌)).hom (hv0 - (GA.map v.op).hom a₁)) :=
      ConcreteCategory.congr_hom (p.naturality π0.op) (hv0 - (GA.map v.op).hom a₁)
    rw [hnat, hb0_eq, ← hbdecomp]
  exact hasLift_simplicialAbelian_horn_of_simplexLift p hsq aLift haLift

/-! #### Part 5.3: Contravariant Hom-limit preservation & `ℕ`-step projective cell replacement -/

private def addEquivOfIso {A B : AddCommGrpCat.{u}} (e : A ≅ B) : A ≃+ B where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv := ConcreteCategory.congr_hom e.hom_inv_id
  right_inv := ConcreteCategory.congr_hom e.inv_hom_id
  map_add' := e.hom.hom.map_add

/-- The contravariant `truncatedHomChainComplex (-, W)` functor on
`(ChainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ`. -/
private abbrev truncatedHomContraFunctor {k : Type u} [Field k]
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    (ChainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ ⥤ ChainComplex AddCommGrpCat.{u} ℕ where
  obj X := truncatedHomChainComplex X.unop W
  map f := truncatedHomPrecomp f.unop W
  map_id X := truncatedHomPrecomp_id X.unop W
  map_comp f g := truncatedHomPrecomp_comp g.unop f.unop W

/-- The contravariant simplicial mapping-space functor `X ↦ mappingSimplicialSet X W`. -/
private def mappingSimplicialSetContraFunctor {k : Type u} [Field k]
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    (ChainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ ⥤ SSet.{u} where
  obj X := mappingSimplicialSet X.unop W
  map f := mappingSimplicialSetPrecomp f.unop W
  map_id X := by
    dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
    rw [unop_id, mappingSimplicialPrecomp_id, Functor.whiskerRight_id']
  map_comp f g := by
    dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
    rw [unop_comp, mappingSimplicialPrecomp_comp, Functor.whiskerRight_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem mappingSimplicialSetContraFunctor_eq {k : Type u} [Field k]
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    ((eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj W) =
      mappingSimplicialSetContraFunctor W := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eHomWhiskerRight_eq_mappingSimplicialSetPrecomp f.unop W

/-- Natural additive equivalence `(truncatedHomChainComplex C W).X 0 ≃+ (C ⟶ W)`. -/
private def truncatedHomZeroEquivHom {k : Type u} [Field k]
    (C W : ChainComplex (ModuleCat.{u} k) ℤ) :
    ((truncatedHomChainComplex C W).X 0 : Type u) ≃+ (C ⟶ W) :=
  (addEquivOfIso (truncatedHomZeroIsoCocycle C W)).trans
    ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C) (negToCochain W)).symm.trans
      (negToCochainHomAddEquiv C W).symm)

private theorem truncatedHomPrecomp_zero_nat {k : Type u} [Field k]
    {C' C : ChainComplex (ModuleCat.{u} k) ℤ} (f : C' ⟶ C)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    (truncatedHomPrecomp f W).f 0 ≫ (truncatedHomZeroIsoCocycle C' W).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C') (negToCochain W) 0) =
      (truncatedHomZeroIsoCocycle C W).hom ≫
        AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain W) 0) ≫ (homCochainPrecomp f W).f 0 := by
  simp only [truncatedHomZeroIsoCocycle, Iso.trans_hom, Category.assoc,
    cyclesZeroIsoCocycle_hom_toCochain, cyclesZeroIsoCocycle_hom_toCochain_assoc]
  rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap (homCochainPrecomp f W)
    ComplexShape.embeddingDownNat boundaryLE_embeddingDownNat_zero (i' := 0) (by simp)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.cyclesMap_i]

private theorem truncatedHomPrecomp_succ_nat {k : Type u} [Field k]
    {C' C : ChainComplex (ModuleCat.{u} k) ℤ} (f : C' ⟶ C)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (m : ℕ) :
    (truncatedHomPrecomp f W).f (m + 1) ≫ (truncatedHomSuccIsoCochain C' W m).hom =
      (truncatedHomSuccIsoCochain C W m).hom ≫
        (homCochainPrecomp f W).f (-((m + 1 : ℕ) : ℤ)) := by
  dsimp only [truncatedHomPrecomp, truncatedHomSuccIsoCochain]
  rw [HomologicalComplex.truncLE'Map_f_eq (homCochainPrecomp f W)
    ComplexShape.embeddingDownNat (not_boundaryLE_embeddingDownNat_succ m)
    (i' := -((m + 1 : ℕ) : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem truncatedHomZeroEquivHom_precomp {k : Type u} [Field k]
    {C' C : ChainComplex (ModuleCat.{u} k) ℤ} (f : C' ⟶ C)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (x : (truncatedHomChainComplex C W).X 0) :
    truncatedHomZeroEquivHom C' W (((truncatedHomPrecomp f W).f 0).hom x) =
      f ≫ truncatedHomZeroEquivHom C W x := by
  apply (negToCochainHomAddEquiv C' W).injective
  apply (CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W)).injective
  apply Subtype.ext
  have h1 := ConcreteCategory.congr_hom (truncatedHomPrecomp_zero_nat f W) x
  change (((truncatedHomZeroIsoCocycle C' W).hom.hom
      (((truncatedHomPrecomp f W).f 0).hom x) :
        CochainComplex.HomComplex.Cocycle (negToCochain C') (negToCochain W) 0) :
        CochainComplex.HomComplex.Cochain (negToCochain C') (negToCochain W) 0) =
      ((homCochainPrecomp f W).f 0).hom
        (((truncatedHomZeroIsoCocycle C W).hom.hom x :
          CochainComplex.HomComplex.Cocycle (negToCochain C) (negToCochain W) 0) :
          CochainComplex.HomComplex.Cochain (negToCochain C) (negToCochain W) 0) at h1
  dsimp only [truncatedHomZeroEquivHom, AddEquiv.trans_apply, addEquivOfIso, AddEquiv.coe_mk,
    Equiv.coe_fn_mk]
  have hL : (CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W))
      ((negToCochainHomAddEquiv C' W)
        ((negToCochainHomAddEquiv C' W).symm
          ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W)).symm
            ((truncatedHomZeroIsoCocycle C' W).hom.hom (((truncatedHomPrecomp f W).f 0).hom x))))) =
      (truncatedHomZeroIsoCocycle C' W).hom.hom (((truncatedHomPrecomp f W).f 0).hom x) := by
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hR : (negToCochainHomAddEquiv C' W)
      (f ≫ (negToCochainHomAddEquiv C W).symm
        ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C) (negToCochain W)).symm
          ((truncatedHomZeroIsoCocycle C W).hom.hom x))) =
      negToCochainMap f ≫ (CochainComplex.HomComplex.Cocycle.equivHom
        (negToCochain C) (negToCochain W)).symm ((truncatedHomZeroIsoCocycle C W).hom.hom x) := by
    change negToCochainMap (f ≫ _) = _
    rw [negToCochainMap_comp]
    congr 1
    exact (negToCochainHomAddEquiv C W).apply_symm_apply _
  have h2 : (((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W))
      (negToCochainMap f ≫ (CochainComplex.HomComplex.Cocycle.equivHom
        (negToCochain C) (negToCochain W)).symm ((truncatedHomZeroIsoCocycle C W).hom.hom x)) :
        CochainComplex.HomComplex.Cocycle _ _ 0) :
        CochainComplex.HomComplex.Cochain _ _ 0) =
      ((homCochainPrecomp f W).f 0).hom
        (((truncatedHomZeroIsoCocycle C W).hom.hom x :
          CochainComplex.HomComplex.Cocycle _ _ 0) :
          CochainComplex.HomComplex.Cochain _ _ 0) := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    subst hpq
    simp [homCochainPrecomp]
  have hR' : ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W)
        (negToCochainMap f ≫ (CochainComplex.HomComplex.Cocycle.equivHom
          (negToCochain C) (negToCochain W)).symm ((truncatedHomZeroIsoCocycle C W).hom.hom x)) :
        CochainComplex.HomComplex.Cocycle (negToCochain C') (negToCochain W) 0) :
        CochainComplex.HomComplex.Cochain (negToCochain C') (negToCochain W) 0) =
      ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W)
        ((negToCochainHomAddEquiv C' W)
          (f ≫ (negToCochainHomAddEquiv C W).symm
            ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C) (negToCochain W)).symm
              ((truncatedHomZeroIsoCocycle C W).hom.hom x)))) :
        CochainComplex.HomComplex.Cocycle (negToCochain C') (negToCochain W) 0) :
        CochainComplex.HomComplex.Cochain (negToCochain C') (negToCochain W) 0) :=
    congrArg Subtype.val
      (congrArg (CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W))
        hR.symm)
  have hL' : ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W)
        ((negToCochainHomAddEquiv C' W)
          ((negToCochainHomAddEquiv C' W).symm
            ((CochainComplex.HomComplex.Cocycle.equivHom (negToCochain C') (negToCochain W)).symm
              ((truncatedHomZeroIsoCocycle C' W).hom.hom (((truncatedHomPrecomp f W).f 0).hom x))))) :
        CochainComplex.HomComplex.Cocycle (negToCochain C') (negToCochain W) 0) :
        CochainComplex.HomComplex.Cochain (negToCochain C') (negToCochain W) 0) =
      (((truncatedHomZeroIsoCocycle C' W).hom.hom (((truncatedHomPrecomp f W).f 0).hom x) :
        CochainComplex.HomComplex.Cocycle (negToCochain C') (negToCochain W) 0) :
        CochainComplex.HomComplex.Cochain (negToCochain C') (negToCochain W) 0) :=
    congrArg Subtype.val hL
  exact hL'.trans (h1.trans (h2.symm.trans hR'))

section TruncatedHomLimits

universe v w

private def isLimit_truncatedHom_zero {k : Type u} [Field k]
    {K : Type v} [Category.{w} K] {D : K ⥤ ChainComplex (ModuleCat.{u} k) ℤ}
    {c : Cocone D} (hc : IsColimit c) (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    IsLimit ((HomologicalComplex.eval AddCommGrpCat.{u} (.down ℕ) 0).mapCone
      ((truncatedHomContraFunctor W).mapCone c.op)) := by
  let mkCocone (s : Cone ((D.op ⋙ truncatedHomContraFunctor W) ⋙
      HomologicalComplex.eval AddCommGrpCat.{u} (.down ℕ) 0)) (x : s.pt) : Cocone D :=
    { pt := W
      ι :=
        { app := fun j ↦ truncatedHomZeroEquivHom (D.obj j) W ((s.π.app (op j)).hom x)
          naturality := fun j₁ j₂ α ↦ by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id]
            have hnat := ConcreteCategory.congr_hom (s.π.naturality α.op) x
            change (s.π.app (op j₁)).hom x =
              ((truncatedHomPrecomp (D.map α) W).f 0).hom ((s.π.app (op j₂)).hom x) at hnat
            exact (truncatedHomZeroEquivHom_precomp (D.map α) W _).symm.trans
              (congrArg (truncatedHomZeroEquivHom (D.obj j₁) W) hnat.symm) } }
  refine
    { lift := fun s ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ (truncatedHomZeroEquivHom c.pt W).symm (hc.desc (mkCocone s x))
          map_zero' := by
            have hzero : hc.desc (mkCocone s 0) = 0 := by
              apply hc.hom_ext; intro j
              rw [hc.fac, Limits.comp_zero]
              change truncatedHomZeroEquivHom (D.obj j) W ((s.π.app (op j)).hom 0) = 0
              rw [map_zero, map_zero]
            rw [hzero, map_zero]; rfl
          map_add' := fun x₁ x₂ ↦ by
            have hadd : hc.desc (mkCocone s (x₁ + x₂)) =
                hc.desc (mkCocone s x₁) + hc.desc (mkCocone s x₂) := by
              apply hc.hom_ext; intro j
              rw [Preadditive.comp_add, hc.fac, hc.fac, hc.fac]
              change truncatedHomZeroEquivHom (D.obj j) W ((s.π.app (op j)).hom (x₁ + x₂)) = _
              rw [map_add, map_add]
            rw [hadd, map_add]; rfl }
      fac := fun s j ↦ by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        apply (truncatedHomZeroEquivHom (D.obj j.unop) W).injective
        change truncatedHomZeroEquivHom (D.obj j.unop) W
          (((truncatedHomPrecomp (c.ι.app j.unop) W).f 0).hom
            ((truncatedHomZeroEquivHom c.pt W).symm (hc.desc (mkCocone s x)))) = _
        rw [truncatedHomZeroEquivHom_precomp]
        dsimp only [Functor.const_obj_obj]
        rw [AddEquiv.apply_symm_apply, hc.fac]
      uniq := fun s m hm ↦ by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        apply (truncatedHomZeroEquivHom c.pt W).injective
        change truncatedHomZeroEquivHom c.pt W (m.hom x) =
          truncatedHomZeroEquivHom c.pt W ((truncatedHomZeroEquivHom c.pt W).symm (hc.desc (mkCocone s x)))
        rw [AddEquiv.apply_symm_apply]
        apply hc.hom_ext; intro j
        rw [hc.fac]
        let y : (truncatedHomChainComplex c.pt W).X 0 := m.hom x
        exact (truncatedHomZeroEquivHom_precomp (c.ι.app j) W y).symm.trans
          (congrArg (truncatedHomZeroEquivHom (D.obj j) W)
            (ConcreteCategory.congr_hom (hm (op j)) x)) }

private def truncatedHomSuccLiftCochain {k : Type u} [Field k]
    {K : Type v} [Category.{w} K] [HasColimitsOfShape K (ModuleCat.{u} k)]
    {D : K ⥤ ChainComplex (ModuleCat.{u} k) ℤ}
    {c : Cocone D} (hc : IsColimit c) (W : ChainComplex (ModuleCat.{u} k) ℤ) (m : ℕ)
    (s : Cone ((D.op ⋙ truncatedHomContraFunctor W) ⋙
      HomologicalComplex.eval AddCommGrpCat.{u} (.down ℕ) (m + 1))) (x : s.pt) :
    CochainComplex.HomComplex.Cochain (negToCochain c.pt) (negToCochain W) (-((m + 1 : ℕ) : ℤ)) :=
  CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
    (isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) (.down ℤ) (-p)) hc).desc
      { pt := W.X (-q)
        ι :=
          { app := fun j ↦
              ((truncatedHomSuccIsoCochain (D.obj j) W m).hom.hom
                ((s.π.app (op j)).hom x)).v p q hpq
            naturality := fun j₁ j₂ α ↦ by
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
                Functor.mapCocone_ι_app, HomologicalComplex.eval_map]
              have hnat := ConcreteCategory.congr_hom (s.π.naturality α.op) x
              change (s.π.app (op j₁)).hom x =
                ((truncatedHomPrecomp (D.map α) W).f (m + 1)).hom ((s.π.app (op j₂)).hom x) at hnat
              have hns := ConcreteCategory.congr_hom (truncatedHomPrecomp_succ_nat (D.map α) W m)
                ((s.π.app (op j₂)).hom x)
              change (truncatedHomSuccIsoCochain (D.obj j₁) W m).hom.hom
                  (((truncatedHomPrecomp (D.map α) W).f (m + 1)).hom
                    ((s.π.app (op j₂)).hom x)) =
                ((homCochainPrecomp (D.map α) W).f (-((m + 1 : ℕ) : ℤ))).hom
                  ((truncatedHomSuccIsoCochain (D.obj j₂) W m).hom.hom
                    ((s.π.app (op j₂)).hom x)) at hns
              rw [← hnat] at hns
              have hv := congrArg
                (fun z : CochainComplex.HomComplex.Cochain _ _ (-((m + 1 : ℕ) : ℤ)) ↦ z.v p q hpq)
                hns
              change _ =
                ((CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (D.map α))).comp
                  ((truncatedHomSuccIsoCochain (D.obj j₂) W m).hom.hom
                    ((s.π.app (op j₂)).hom x)) (zero_add _)).v p q hpq at hv
              rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add _) p p q
                (add_zero p) hpq] at hv
              exact hv.symm } }

private def isLimit_truncatedHom_succ {k : Type u} [Field k]
    {K : Type v} [Category.{w} K] [HasColimitsOfShape K (ModuleCat.{u} k)]
    {D : K ⥤ ChainComplex (ModuleCat.{u} k) ℤ}
    {c : Cocone D} (hc : IsColimit c) (W : ChainComplex (ModuleCat.{u} k) ℤ) (m : ℕ) :
    IsLimit ((HomologicalComplex.eval AddCommGrpCat.{u} (.down ℕ) (m + 1)).mapCone
      ((truncatedHomContraFunctor W).mapCone c.op)) := by
  let deg : ℤ := -((m + 1 : ℕ) : ℤ)
  let hcEval (p : ℤ) : IsColimit ((HomologicalComplex.eval (ModuleCat.{u} k) (.down ℤ) p).mapCocone c) :=
    isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) (.down ℤ) p) hc
  let liftHom (s : Cone ((D.op ⋙ truncatedHomContraFunctor W) ⋙
      HomologicalComplex.eval AddCommGrpCat.{u} (.down ℕ) (m + 1))) :
      s.pt ⟶ (truncatedHomChainComplex c.pt W).X (m + 1) :=
    AddCommGrpCat.ofHom
      { toFun := fun x ↦ (truncatedHomSuccIsoCochain c.pt W m).inv.hom
          (truncatedHomSuccLiftCochain hc W m s x)
        map_zero' := by
          have hz : truncatedHomSuccLiftCochain hc W m s 0 = 0 := by
            apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
            apply (hcEval (-p)).hom_ext; intro j
            dsimp only [truncatedHomSuccLiftCochain]
            rw [CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.zero_v,
              Limits.comp_zero, (hcEval (-p)).fac]
            have h0 : ((s.π.app (op j)).hom (0 : s.pt) :
                (truncatedHomChainComplex (D.obj j) W).X (m + 1)) = 0 := map_zero _
            change ((truncatedHomSuccIsoCochain (D.obj j) W m).hom.hom
              ((s.π.app (op j)).hom 0)).v p q hpq = 0
            rw [h0, map_zero, CochainComplex.HomComplex.Cochain.zero_v]
          rw [hz, map_zero]; rfl
        map_add' := fun x₁ x₂ ↦ by
          have ha : truncatedHomSuccLiftCochain hc W m s (x₁ + x₂) =
              truncatedHomSuccLiftCochain hc W m s x₁ +
              truncatedHomSuccLiftCochain hc W m s x₂ := by
            apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
            apply (hcEval (-p)).hom_ext; intro j
            dsimp only [truncatedHomSuccLiftCochain]
            rw [CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.add_v,
              CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.mk_v,
              Preadditive.comp_add, (hcEval (-p)).fac, (hcEval (-p)).fac, (hcEval (-p)).fac]
            have hadd : ((s.π.app (op j)).hom (x₁ + x₂) :
                (truncatedHomChainComplex (D.obj j) W).X (m + 1)) =
                (s.π.app (op j)).hom x₁ + (s.π.app (op j)).hom x₂ := map_add _ _ _
            change ((truncatedHomSuccIsoCochain (D.obj j) W m).hom.hom
                ((s.π.app (op j)).hom (x₁ + x₂))).v p q hpq =
              ((truncatedHomSuccIsoCochain (D.obj j) W m).hom.hom
                ((s.π.app (op j)).hom x₁)).v p q hpq +
              ((truncatedHomSuccIsoCochain (D.obj j) W m).hom.hom
                ((s.π.app (op j)).hom x₂)).v p q hpq
            rw [hadd, map_add, CochainComplex.HomComplex.Cochain.add_v]
          rw [ha, map_add]; rfl }
  refine
    { lift := liftHom
      fac := fun s j ↦ by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        apply (addEquivOfIso (truncatedHomSuccIsoCochain (D.obj j.unop) W m)).injective
        have hns := ConcreteCategory.congr_hom (truncatedHomPrecomp_succ_nat (c.ι.app j.unop) W m)
          ((truncatedHomSuccIsoCochain c.pt W m).inv.hom (truncatedHomSuccLiftCochain hc W m s x))
        change (truncatedHomSuccIsoCochain (D.obj j.unop) W m).hom.hom
            (((truncatedHomPrecomp (c.ι.app j.unop) W).f (m + 1)).hom
              ((truncatedHomSuccIsoCochain c.pt W m).inv.hom
                (truncatedHomSuccLiftCochain hc W m s x))) =
          ((homCochainPrecomp (c.ι.app j.unop) W).f deg).hom
            ((truncatedHomSuccIsoCochain c.pt W m).hom.hom
              ((truncatedHomSuccIsoCochain c.pt W m).inv.hom
                (truncatedHomSuccLiftCochain hc W m s x))) at hns
        have hcancel : (truncatedHomSuccIsoCochain c.pt W m).hom.hom
            ((truncatedHomSuccIsoCochain c.pt W m).inv.hom
              (truncatedHomSuccLiftCochain hc W m s x)) =
            truncatedHomSuccLiftCochain hc W m s x :=
          ConcreteCategory.congr_hom (truncatedHomSuccIsoCochain c.pt W m).inv_hom_id _
        rw [hcancel] at hns
        have hEqL : (addEquivOfIso (truncatedHomSuccIsoCochain (D.obj j.unop) W m))
            (((liftHom s ≫ (((HomologicalComplex.eval AddCommGrpCat.{u} (.down ℕ) (m + 1)).mapCone
              ((truncatedHomContraFunctor W).mapCone c.op)).π.app j)).hom) x) =
          (truncatedHomSuccIsoCochain (D.obj j.unop) W m).hom.hom
            (((truncatedHomPrecomp (c.ι.app j.unop) W).f (m + 1)).hom
              ((truncatedHomSuccIsoCochain c.pt W m).inv.hom
                (truncatedHomSuccLiftCochain hc W m s x))) := rfl
        rw [hEqL, hns]
        apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
        change ((CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (c.ι.app j.unop))).comp
          (truncatedHomSuccLiftCochain hc W m s x) (zero_add deg)).v p q hpq = _
        rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add deg) p p q (add_zero p) hpq]
        dsimp only [truncatedHomSuccLiftCochain]
        rw [CochainComplex.HomComplex.Cochain.mk_v]
        exact (hcEval (-p)).fac _ j.unop
      uniq := fun s f hf ↦ by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        apply (addEquivOfIso (truncatedHomSuccIsoCochain c.pt W m)).injective
        change (truncatedHomSuccIsoCochain c.pt W m).hom.hom (f.hom x) =
          (truncatedHomSuccIsoCochain c.pt W m).hom.hom
            ((truncatedHomSuccIsoCochain c.pt W m).inv.hom
              (truncatedHomSuccLiftCochain hc W m s x))
        have hcan : (truncatedHomSuccIsoCochain c.pt W m).hom.hom
            ((truncatedHomSuccIsoCochain c.pt W m).inv.hom
              (truncatedHomSuccLiftCochain hc W m s x)) =
            truncatedHomSuccLiftCochain hc W m s x :=
          ConcreteCategory.congr_hom (truncatedHomSuccIsoCochain c.pt W m).inv_hom_id _
        rw [hcan]
        apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
        dsimp only [truncatedHomSuccLiftCochain]
        rw [CochainComplex.HomComplex.Cochain.mk_v]
        apply (hcEval (-p)).hom_ext; intro j
        rw [(hcEval (-p)).fac]
        have hns := ConcreteCategory.congr_hom (truncatedHomPrecomp_succ_nat (c.ι.app j) W m) (f.hom x)
        have hfj := ConcreteCategory.congr_hom (hf (op j)) x
        change ((truncatedHomPrecomp (c.ι.app j) W).f (m + 1)).hom (f.hom x) =
          (s.π.app (op j)).hom x at hfj
        change (truncatedHomSuccIsoCochain (D.obj j) W m).hom.hom
            (((truncatedHomPrecomp (c.ι.app j) W).f (m + 1)).hom (f.hom x)) =
          ((homCochainPrecomp (c.ι.app j) W).f deg).hom
            ((truncatedHomSuccIsoCochain c.pt W m).hom.hom (f.hom x)) at hns
        rw [hfj] at hns
        have hv := congrArg (fun z : CochainComplex.HomComplex.Cochain _ _ deg ↦ z.v p q hpq) hns
        change _ = ((CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (c.ι.app j))).comp
          ((truncatedHomSuccIsoCochain c.pt W m).hom.hom (f.hom x)) (zero_add deg)).v p q hpq at hv
        rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add deg) p p q (add_zero p) hpq] at hv
        exact hv.symm }

/-- For any small diagram `D : K ⥤ ChainComplex (ModuleCat.{u} k) ℤ`, any colimit cocone `c`, and
any target complex `W`, the contravariant simplicial mapping space `mappingSimplicialSet (-, W)`
sends `c.op` to a limit cone in `SSet.{u}`. -/
private def isLimit_mappingSimplicialSet_of_isColimit {k : Type u} [Field k]
    {K : Type v} [Category.{w} K]
    [HasColimitsOfShape K (ModuleCat.{u} k)]
    [PreservesLimitsOfShape Kᵒᵖ (forget AddCommGrpCat.{u})]
    {D : K ⥤ ChainComplex (ModuleCat.{u} k) ℤ}
    {c : Cocone D} (hc : IsColimit c) (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    IsLimit ((mappingSimplicialSetContraFunctor W).mapCone c.op) := by
  have hTrunc : IsLimit ((truncatedHomContraFunctor W).mapCone c.op) :=
    HomologicalComplex.isLimitOfEval _ _ fun n ↦ match n with
      | 0 => isLimit_truncatedHom_zero hc W
      | m + 1 => isLimit_truncatedHom_succ hc W m
  letI : CategoryTheory.Abelian.DoldKan.Γ.IsEquivalence :=
    (CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{u})).isEquivalence_inverse
  let hΓ : IsLimit (CategoryTheory.Abelian.DoldKan.Γ.mapCone
      ((truncatedHomContraFunctor W).mapCone c.op)) :=
    isLimitOfPreserves CategoryTheory.Abelian.DoldKan.Γ hTrunc
  let Wf : SimplicialObject AddCommGrpCat.{u} ⥤ SSet.{u} :=
    (Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
      (forget AddCommGrpCat.{u})
  have : PreservesLimitsOfShape Kᵒᵖ Wf := by
    have hcomp : ∀ d : SimplexCategoryᵒᵖ,
        PreservesLimitsOfShape Kᵒᵖ (Wf ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d) := fun d ↦ by
      have hiso : Wf ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d ≅
          (evaluation SimplexCategoryᵒᵖ AddCommGrpCat.{u}).obj d ⋙ forget AddCommGrpCat.{u} :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp [Wf])
      exact preservesLimitsOfShape_of_natIso hiso.symm
    exact preservesLimitsOfShape_of_evaluation Wf Kᵒᵖ hcomp
  exact isLimitOfPreserves Wf hΓ

end TruncatedHomLimits

/-! ##### Sphere and disk chain complexes and fibration property -/

/-- Sphere chain complex `S^n` concentrated in degree `n` with value `k`. -/
private def sphereComplex (k : Type u) [Field k] (n : ℤ) :
    ChainComplex (ModuleCat.{u} k) ℤ where
  X m := if m = n then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- Disk chain complex `D^{n+1}` with `k` in degrees `n` and `n + 1`, identity differential
`d_{n+1, n} = id_k`, and `PUnit` elsewhere. -/
private def diskComplex (k : Type u) [Field k] (n : ℤ) :
    ChainComplex (ModuleCat.{u} k) ℤ where
  X m := if m = n ∨ m = n + 1 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}
  d i j :=
    if hi : i = n + 1 then
      if hj : j = n then
        eqToHom (by simp [hi]) ≫ 𝟙 (ModuleCat.of k k) ≫ eqToHom (by simp [hj])
      else 0
    else 0
  shape i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    by_cases hi : i = n + 1
    · by_cases hj : j = n
      · omega
      · simp [hi, hj]
    · simp [hi]
  d_comp_d' i j l _ _ := by
    by_cases hi : i = n + 1
    · by_cases hj : j = n
      · simp [hi, hj]
      · simp [hi, hj]
    · simp [hi]

/-- Canonical inclusion `S^n ↪ D^{n+1}` (identity in degree `n`, zero elsewhere). -/
private def sphereToDisk (k : Type u) [Field k] (n : ℤ) :
    sphereComplex k n ⟶ diskComplex k n where
  f m :=
    if hm : m = n then
      eqToHom (by dsimp only [sphereComplex]; simp [hm]) ≫
        𝟙 (ModuleCat.of k k) ≫
        eqToHom (by dsimp only [diskComplex]; simp [hm])
    else 0
  comm' i j _ := by
    have hdS : (sphereComplex k n).d i j = 0 := rfl
    rw [hdS, Limits.zero_comp]
    by_cases hi : i = n
    · have hne : i ≠ n + 1 := by omega
      have hdD : (diskComplex k n).d i j = 0 := dite_eq_right (fun h ↦ (hne h).elim)
      rw [hdD, Limits.comp_zero]
    · simp [hi]

/-- Construct a chain map `S^n ⟶ C` from any cycle `z ∈ ker(C.d n (n - 1))`. -/
private def sphereMapOfCycle {k : Type u} [Field k] {C : ChainComplex (ModuleCat.{u} k) ℤ}
    (n : ℤ) (z : C.X n) (hz : (C.d n (n - 1)).hom z = 0) :
    sphereComplex k n ⟶ C where
  f m :=
    if hm : m = n then
      eqToHom (by dsimp only [sphereComplex]; simp [hm]) ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k (C.X n) z) ≫
        eqToHom (congrArg C.X hm.symm)
    else 0
  comm' i j hij := by
    have hdS : (sphereComplex k n).d i j = 0 := rfl
    rw [hdS, Limits.zero_comp]
    simp only [ComplexShape.down_Rel] at hij
    by_cases hi : i = n
    · rcases hi with rfl
      have hj : j = i - 1 := by omega
      rcases hj with rfl
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, Category.assoc]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
      change (C.d i (i - 1)).hom
        (((eqToHom (by dsimp only [sphereComplex]; simp) :
          (sphereComplex k i).X i ⟶ ModuleCat.of k k).hom r) • z) = 0
      rw [map_smul, hz, smul_zero]
    · simp [hi]

/-- Construct a chain map `D^{n+1} ⟶ C` from any element `b : C.X (n + 1)`. -/
private def diskMapOfElem {k : Type u} [Field k] {C : ChainComplex (ModuleCat.{u} k) ℤ}
    (n : ℤ) (b : C.X (n + 1)) :
    diskComplex k n ⟶ C where
  f m :=
    if hm1 : m = n then
      eqToHom (by dsimp only [diskComplex]; simp [hm1]) ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k (C.X n) ((C.d (n + 1) n).hom b)) ≫
        eqToHom (congrArg C.X hm1.symm)
    else if hm2 : m = n + 1 then
      eqToHom (by dsimp only [diskComplex]; simp [hm2]) ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k (C.X (n + 1)) b) ≫
        eqToHom (congrArg C.X hm2.symm)
    else 0
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    by_cases hi1 : i = n
    · subst hi1
      have hj : j = i - 1 := by omega
      subst hj
      have hne : i ≠ i + 1 := by omega
      have hdD : (diskComplex k i).d i (i - 1) = 0 := dite_eq_right (fun h ↦ (hne h).elim)
      rw [hdD, Limits.zero_comp]
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, Category.assoc]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
      change (C.d i (i - 1)).hom
        (((eqToHom (by dsimp only [diskComplex]; simp) :
          (diskComplex k i).X i ⟶ ModuleCat.of k k).hom r) • (C.d (i + 1) i).hom b) = 0
      rw [map_smul]
      have hdd := ConcreteCategory.congr_hom (C.d_comp_d (i + 1) i (i - 1)) b
      change (C.d i (i - 1)).hom ((C.d (i + 1) i).hom b) = 0 at hdd
      rw [hdd, smul_zero]
    · by_cases hi2 : i = n + 1
      · subst hi2
        have hj : j = n := by omega
        subst hj
        dsimp only [diskComplex]
        simp only [hi1, ↓reduceDIte, eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
        let e1 : (if j + 1 = j ∨ j + 1 = j + 1 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}) ⟶
            ModuleCat.of k k := eqToHom (by simp)
        let e2 : ModuleCat.of k k ⟶
            (if j = j ∨ j = j + 1 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}) :=
          eqToHom (by simp)
        let e3 : (if j = j ∨ j = j + 1 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}) ⟶
            ModuleCat.of k k := eqToHom (by simp)
        change (C.d (j + 1) j).hom ((e1.hom r) • b) =
          (e3.hom (e2.hom (e1.hom r))) • (C.d (j + 1) j).hom b
        rw [map_smul]
        have htr2 : e1 ≫ e2 ≫ e3 = e1 := by dsimp only [e1, e2, e3]; simp
        exact congrArg (· • (C.d (j + 1) j).hom b) (ConcreteCategory.congr_hom htr2 r).symm
      · have hdD : (diskComplex k n).d i j = 0 := dite_eq_right (fun h ↦ (hi2 h).elim)
        rw [hdD, Limits.zero_comp]
        simp [hi1, hi2]

private theorem sphereToDisk_comp_diskMapOfElem {k : Type u} [Field k]
    {C : ChainComplex (ModuleCat.{u} k) ℤ} (n : ℤ) (b : C.X (n + 1)) :
    sphereToDisk k n ≫ diskMapOfElem n b =
      sphereMapOfCycle n ((C.d (n + 1) n).hom b) (by
        have h := ConcreteCategory.congr_hom (C.d_comp_d (n + 1) n (n - 1)) b
        exact h) := by
  apply HomologicalComplex.hom_ext
  intro m
  change (sphereToDisk k n).f m ≫ (diskMapOfElem n b).f m = (sphereMapOfCycle n _ _).f m
  dsimp only [sphereToDisk, diskMapOfElem, sphereMapOfCycle]
  by_cases hm : m = n
  · rcases hm with rfl; simp
  · simp [hm]

/-- `mappingSimplicialSetPrecomp (sphereToDisk k n) W` is a Kan fibration in `SSet.{u}` for every
`n : ℤ` and every target complex `W`. -/
private theorem fibration_mappingSimplicialSetPrecomp_sphereToDisk {k : Type u} [Field k]
    (n : ℤ) (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    Fibration (mappingSimplicialSetPrecomp (sphereToDisk k n) W) := by
  apply fibration_doldKan_gamma_map
  intro p
  let deg : ℤ := -((p + 1 : ℕ) : ℤ)
  have hnat := truncatedHomPrecomp_succ_nat (sphereToDisk k n) W p
  intro y
  let z : CochainComplex.HomComplex.Cochain (negToCochain (sphereComplex k n)) (negToCochain W) deg :=
    (truncatedHomSuccIsoCochain (sphereComplex k n) W p).hom.hom y
  let zLift : CochainComplex.HomComplex.Cochain (negToCochain (diskComplex k n)) (negToCochain W) deg :=
    CochainComplex.HomComplex.Cochain.mk fun a b hab ↦
      if ha : -a = n then
        (eqToHom (by dsimp only [negToCochain, diskComplex]; simp [ha]) :
            (negToCochain (diskComplex k n)).X a ⟶ ModuleCat.of k k) ≫
          (eqToHom (by dsimp only [negToCochain, sphereComplex]; simp [ha]) :
            ModuleCat.of k k ⟶ (negToCochain (sphereComplex k n)).X a) ≫
          z.v a b hab
      else 0
  refine ⟨(truncatedHomSuccIsoCochain (diskComplex k n) W p).inv.hom zLift, ?_⟩
  apply (addEquivOfIso (truncatedHomSuccIsoCochain (sphereComplex k n) W p)).injective
  have h1 := ConcreteCategory.congr_hom hnat
    ((truncatedHomSuccIsoCochain (diskComplex k n) W p).inv.hom zLift)
  change (truncatedHomSuccIsoCochain (sphereComplex k n) W p).hom.hom
      (((truncatedHomPrecomp (sphereToDisk k n) W).f (p + 1)).hom _) =
    ((homCochainPrecomp (sphereToDisk k n) W).f deg).hom
      ((truncatedHomSuccIsoCochain (diskComplex k n) W p).hom.hom
        ((truncatedHomSuccIsoCochain (diskComplex k n) W p).inv.hom zLift)) at h1
  have hcan : (truncatedHomSuccIsoCochain (diskComplex k n) W p).hom.hom
      ((truncatedHomSuccIsoCochain (diskComplex k n) W p).inv.hom zLift) = zLift :=
    ConcreteCategory.congr_hom (truncatedHomSuccIsoCochain (diskComplex k n) W p).inv_hom_id zLift
  rw [hcan] at h1
  change (truncatedHomSuccIsoCochain (sphereComplex k n) W p).hom.hom
      (((truncatedHomPrecomp (sphereToDisk k n) W).f (p + 1)).hom _) = z
  rw [h1]
  apply CochainComplex.HomComplex.Cochain.ext; intro a b hab
  change ((CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (sphereToDisk k n))).comp
    zLift (zero_add deg)).v a b hab = z.v a b hab
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add deg) a a b (add_zero a) hab]
  dsimp only [zLift]
  rw [CochainComplex.HomComplex.Cochain.mk_v]
  change (sphereToDisk k n).f (-a) ≫ (if ha : -a = n then _ else 0) = z.v a b hab
  by_cases ha : -a = n
  · dsimp only [sphereToDisk]
    simp only [ha, ↓reduceDIte, Category.id_comp, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl]
  · have hzero : (sphereToDisk k n).f (-a) = 0 := dite_eq_right (fun h ↦ (ha h).elim)
    rw [hzero, Limits.zero_comp]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
    have hPUnit : (negToCochain (sphereComplex k n)).X a = ModuleCat.of k PUnit.{u + 1} := by
      dsimp only [negToCochain, sphereComplex]; simp [ha]
    have hu0 : u = 0 := by
      have : Subsingleton ((negToCochain (sphereComplex k n)).X a) := by
        rw [hPUnit]; infer_instance
      exact Subsingleton.elim u 0
    rw [hu0, map_zero, map_zero]

/-- `mappingSimplicialSet 0 W` is terminal in `SSet.{u}`. -/
private def isTerminal_mappingSimplicialSet_zero {k : Type u} [Field k]
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    IsTerminal (mappingSimplicialSet (0 : ChainComplex (ModuleCat.{u} k) ℤ) W) := by
  letI : CategoryTheory.Abelian.DoldKan.Γ.IsEquivalence :=
    (CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{u})).isEquivalence_inverse
  have hsub : ∀ d : SimplexCategoryᵒᵖ,
      Subsingleton ((mappingSimplicialSet (0 : ChainComplex (ModuleCat.{u} k) ℤ) W).obj d) := by
    intro d
    have hT0 : IsZero (truncatedHomChainComplex (0 : ChainComplex (ModuleCat.{u} k) ℤ) W) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      apply HomologicalComplex.hom_ext; intro m
      cases m with
      | zero =>
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        apply (truncatedHomZeroEquivHom 0 W).injective
        change truncatedHomZeroEquivHom 0 W x = truncatedHomZeroEquivHom 0 W 0
        exact (Limits.isZero_zero (ChainComplex (ModuleCat.{u} k) ℤ)).eq_of_src _ _
      | succ r =>
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        apply (addEquivOfIso (truncatedHomSuccIsoCochain (0 : ChainComplex (ModuleCat.{u} k) ℤ) W r)).injective
        apply CochainComplex.HomComplex.Cochain.ext; intro a b hab
        exact ((HomologicalComplex.eval (ModuleCat.{u} k) (.down ℤ) (-a)).map_isZero
          (Limits.isZero_zero (ChainComplex (ModuleCat.{u} k) ℤ))).eq_of_src _ _
    have hΓz : IsZero (mappingSimplicialAbelianGroup (0 : ChainComplex (ModuleCat.{u} k) ℤ) W) :=
      CategoryTheory.Abelian.DoldKan.Γ.map_isZero hT0
    have hd : IsZero ((mappingSimplicialAbelianGroup (0 : ChainComplex (ModuleCat.{u} k) ℤ) W).obj d) :=
      ((evaluation SimplexCategoryᵒᵖ AddCommGrpCat.{u}).obj d).map_isZero hΓz
    refine ⟨fun x y ↦ ?_⟩
    have hx := ConcreteCategory.congr_hom (hd.eq_of_src (𝟙 _) 0) x
    have hy := ConcreteCategory.congr_hom (hd.eq_of_src (𝟙 _) 0) y
    exact hx.trans hy.symm
  refine IsTerminal.ofUniqueHom (fun X ↦
    { app := fun d ↦ ↾fun _ ↦ (0 : (mappingSimplicialAbelianGroup (0 : ChainComplex (ModuleCat.{u} k) ℤ) W).obj d)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; exact @Subsingleton.elim _ (hsub _) _ _ }) ?_
  intro X f
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
  exact @Subsingleton.elim _ (hsub d) _ _

/-! ##### Injective-fibration closure properties in `K ⥤ SSet.{u}` -/

/-- Right adjoint to evaluation at `j : K` on `K ⥤ SSet.{u}`: sends `A` to `i ↦ ∏ (i ⟶ j), A`. -/
private abbrev prodHom (K : Type u) [SmallCategory K] (j : K) : SSet.{u} ⥤ (K ⥤ SSet.{u}) where
  obj A :=
    { obj := fun i ↦ ∏ᶜ (fun _ : i ⟶ j ↦ A)
      map := fun {i₁ i₂} f ↦ Limits.Pi.lift (fun g : i₂ ⟶ j ↦ Limits.Pi.π (fun _ : i₁ ⟶ j ↦ A) (f ≫ g))
      map_id := fun i ↦ by apply Limits.Pi.hom_ext; intro g; simp
      map_comp := fun f₁ f₂ ↦ by apply Limits.Pi.hom_ext; intro g; simp }
  map q :=
    { app := fun i ↦ Limits.Pi.map (fun _ : i ⟶ j ↦ q)
      naturality := fun i₁ i₂ f ↦ by apply Limits.Pi.hom_ext; intro g; simp }
  map_id A := by ext i : 2; apply Limits.Pi.hom_ext; intro g; simp
  map_comp q₁ q₂ := by ext i : 2; apply Limits.Pi.hom_ext; intro g; simp

private theorem injectiveFibrations_prodHom {K : Type u} [SmallCategory K] (j : K)
    {A B : SSet.{u}} (q : A ⟶ B) [Fibration q] :
    injectiveFibrations K SSet.{u} ((prodHom K j).map q) := by
  rw [injectiveFibrations_iff]
  intro X Y i hiCof hiWe
  have : Cofibration (i.app j) := (injectiveCofibrations_iff i).1 hiCof j
  have : WeakEquivalence (i.app j) := (diagramWeakEquivalences_iff i).1 hiWe j
  have : HasLiftingProperty (i.app j) q := inferInstance
  constructor
  intro u v hsq
  let sqj : CommSq (u.app j ≫ Limits.Pi.π (fun _ : j ⟶ j ↦ A) (𝟙 j)) (i.app j) q
      (v.app j ≫ Limits.Pi.π (fun _ : j ⟶ j ↦ B) (𝟙 j)) :=
    ⟨by
      have h0 := congrArg (· ≫ Limits.Pi.π (fun _ : j ⟶ j ↦ B) (𝟙 j)) (NatTrans.congr_app hsq.w j)
      simpa [prodHom, Category.assoc] using h0⟩
  let lj : Y.obj j ⟶ A := sqj.lift
  let L : Y ⟶ (prodHom K j).obj A :=
    { app := fun k ↦ Limits.Pi.lift (fun α : k ⟶ j ↦ Y.map α ≫ lj)
      naturality := fun k₁ k₂ f ↦ by
        apply Limits.Pi.hom_ext; intro α
        simp [prodHom, Category.assoc] }
  refine ⟨⟨L, ?_, ?_⟩⟩
  · ext k : 2; apply Limits.Pi.hom_ext; intro α
    dsimp only [L]
    simp only [NatTrans.comp_app, Category.assoc]
    rw [Limits.Pi.lift_comp_π, ← NatTrans.naturality_assoc i α, sqj.fac_left]
    have hu := congrArg (· ≫ Limits.Pi.π (fun _ : j ⟶ j ↦ A) (𝟙 j)) (u.naturality α)
    simp only [prodHom, Category.assoc, Limits.Pi.lift_comp_π, Category.comp_id] at hu
    exact hu
  · ext k : 2; apply Limits.Pi.hom_ext; intro α
    dsimp only [L, prodHom]
    simp only [NatTrans.comp_app, Category.assoc, Limits.Pi.map_π]
    rw [Limits.Pi.lift_comp_π_assoc, Category.assoc, sqj.fac_right]
    have hv := congrArg (· ≫ Limits.Pi.π (fun _ : j ⟶ j ↦ B) (𝟙 j)) (v.naturality α)
    simp only [prodHom, Category.assoc, Limits.Pi.lift_comp_π, Category.comp_id] at hv
    exact hv

private theorem injectiveFibrations_of_isIso {K : Type u} [SmallCategory K]
    {X Y : K ⥤ SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    injectiveFibrations K SSet.{u} f := by
  rw [injectiveFibrations_iff]
  intro _ _ i _ _
  infer_instance

private theorem injectiveFibrations_comp {K : Type u} [SmallCategory K]
    {X Y Z : K ⥤ SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : injectiveFibrations K SSet.{u} f) (hg : injectiveFibrations K SSet.{u} g) :
    injectiveFibrations K SSet.{u} (f ≫ g) := by
  rw [injectiveFibrations_iff] at hf hg ⊢
  intro _ _ i hiCof hiWe
  have := hf i hiCof hiWe
  have := hg i hiCof hiWe
  infer_instance

private theorem injectiveFibrations_of_isPullback {K : Type u} [SmallCategory K]
    {P X Y Z : K ⥤ SSet.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback fst snd f g) (hg : injectiveFibrations K SSet.{u} g) :
    injectiveFibrations K SSet.{u} fst := by
  rw [injectiveFibrations_iff] at hg ⊢
  intro A B i hiCof hiWe
  have := hg i hiCof hiWe
  constructor
  intro u v hsq
  let sqY : CommSq (u ≫ snd) i g (v ≫ f) :=
    ⟨by rw [Category.assoc, ← hpb.w, ← Category.assoc, hsq.w, Category.assoc]⟩
  refine ⟨⟨hpb.lift v sqY.lift sqY.fac_right.symm, ?_, hpb.lift_fst _ _ _⟩⟩
  apply hpb.hom_ext
  · rw [Category.assoc, hpb.lift_fst, hsq.w]
  · rw [Category.assoc, hpb.lift_snd, sqY.fac_left]

private theorem injectiveFibrations_piMap {K : Type u} [SmallCategory K]
    {ι : Type u} {F G : ι → (K ⥤ SSet.{u})} (p : ∀ a : ι, F a ⟶ G a)
    (hp : ∀ a : ι, injectiveFibrations K SSet.{u} (p a)) :
    injectiveFibrations K SSet.{u} (Limits.Pi.map p) := by
  rw [injectiveFibrations_iff]
  intro A B i hiCof hiWe
  constructor
  intro u v hsq
  have hlif : ∀ a : ι, HasLiftingProperty i (p a) := fun a ↦
    (injectiveFibrations_iff (p a)).1 (hp a) i hiCof hiWe
  let sqa (a : ι) : CommSq (u ≫ Limits.Pi.π F a) i (p a) (v ≫ Limits.Pi.π G a) :=
    ⟨by
      have h := congrArg (· ≫ Limits.Pi.π G a) hsq.w
      simpa [Category.assoc] using h⟩
  let L : B ⟶ ∏ᶜ F := Limits.Pi.lift (fun a ↦ (sqa a).lift)
  refine ⟨⟨L, ?_, ?_⟩⟩
  · apply Limits.Pi.hom_ext; intro a; simp [L, (sqa a).fac_left]
  · apply Limits.Pi.hom_ext; intro a; simp [L, (sqa a).fac_right]

private theorem isInjectivelyFibrant_of_natInvLimit {K : Type u} [SmallCategory K]
    (R : ℕᵒᵖ ⥤ (K ⥤ SSet.{u}))
    (h0 : IsTerminal (R.obj (op 0)))
    (hstep : ∀ m : ℕ, injectiveFibrations K SSet.{u} (R.map (homOfLE (Nat.le_succ m)).op))
    {t : Cone R} (ht : IsLimit t) :
    IsInjectivelyFibrant t.pt := by
  rw [IsInjectivelyFibrant, injectiveFibrations_iff]
  intro X Y i hiCof hiWe
  constructor
  intro u v hsq
  have hlif (m : ℕ) : HasLiftingProperty i (R.map (homOfLE (Nat.le_succ m)).op) :=
    (injectiveFibrations_iff _).1 (hstep m) i hiCof hiWe
  let build : (m : ℕ) → { f : Y ⟶ R.obj (op m) // i ≫ f = u ≫ t.π.app (op m) } :=
    Nat.rec ⟨h0.from Y, h0.hom_ext _ _⟩ fun m prev ↦
      let sq : CommSq (u ≫ t.π.app (op (m + 1))) i (R.map (homOfLE (Nat.le_succ m)).op) prev.1 :=
        ⟨by rw [Category.assoc, t.w (homOfLE (Nat.le_succ m)).op, prev.2]⟩
      ⟨sq.lift, sq.fac_left⟩
  have hbuild_step (m : ℕ) :
      (build (m + 1)).1 ≫ R.map (homOfLE (Nat.le_succ m)).op = (build m).1 :=
    CommSq.fac_right _
  have hbuild_le : ∀ {m n : ℕ} (hmn : m ≤ n),
      (build n).1 ≫ R.map (homOfLE hmn).op = (build m).1 := by
    intro m n hmn
    induction hmn with
    | refl =>
      change (build m).1 ≫ R.map (𝟙 (op m)) = (build m).1
      rw [R.map_id, Category.comp_id]
    | @step k hmk ih =>
      have hfac : (homOfLE (Nat.le_succ_of_le hmk)).op =
          (homOfLE (Nat.le_succ k)).op ≫ (homOfLE hmk).op := rfl
      rw [hfac, R.map_comp, ← Category.assoc, hbuild_step k, ih]
  let cY : Cone R :=
    { pt := Y
      π :=
        { app := fun m ↦ (build m.unop).1
          naturality := fun m₁ m₂ α ↦ by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.id_comp]
            exact (hbuild_le (leOfHom α.unop)).symm } }
  refine ⟨⟨ht.lift cY, ?_, (Functor.isTerminalConst K terminalIsTerminal).hom_ext _ _⟩⟩
  apply ht.hom_ext; intro m
  rw [Category.assoc, ht.fac]
  exact (build m.unop).2

/-! ##### `ℕ`-step projective cell replacement of a `J`-diagram of chain complexes -/

/-- Left adjoint to evaluation at `j : J` on `J ⥤ ChainComplex (ModuleCat.{u} k) ℤ`:
`(freeObj j C).obj i = ∐ (j ⟶ i), C`. -/
private abbrev freeObj {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (j : J) (C : ChainComplex (ModuleCat.{u} k) ℤ) :
    J ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj i := ∐ fun (_ : j ⟶ i) ↦ C
  map {i₁ i₂} f := Limits.Sigma.desc (fun g : j ⟶ i₁ ↦ Limits.Sigma.ι (fun _ : j ⟶ i₂ ↦ C) (g ≫ f))
  map_id i := by apply Limits.Sigma.hom_ext; intro g; simp
  map_comp f₁ f₂ := by apply Limits.Sigma.hom_ext; intro g; simp

private def freeObjMap {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (j : J) {C D : ChainComplex (ModuleCat.{u} k) ℤ} (φ : C ⟶ D) :
    freeObj j C ⟶ freeObj j D where
  app i := Limits.Sigma.map (fun _ : j ⟶ i ↦ φ)
  naturality i₁ i₂ f := by apply Limits.Sigma.hom_ext; intro g; simp [freeObj]

private def freeObjDesc {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (j : J) {C : ChainComplex (ModuleCat.{u} k) ℤ}
    {G : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (φ : C ⟶ G.obj j) :
    freeObj j C ⟶ G where
  app i := Limits.Sigma.desc (fun g : j ⟶ i ↦ φ ≫ G.map g)
  naturality i₁ i₂ f := by apply Limits.Sigma.hom_ext; intro g; simp [freeObj]

private theorem freeObjMap_comp_freeObjDesc {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (j : J) {C D : ChainComplex (ModuleCat.{u} k) ℤ} (ψ : C ⟶ D)
    {G : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (φ : D ⟶ G.obj j) :
    freeObjMap j ψ ≫ freeObjDesc j φ = freeObjDesc j (ψ ≫ φ) := by
  ext i : 2; apply Limits.Sigma.hom_ext; intro g; simp [freeObjMap, freeObjDesc]

private def mappingFreeObjIsoApp {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (j : J) (C W : ChainComplex (ModuleCat.{u} k) ℤ) (i : Jᵒᵖ) :
    ((freeObj j C).op ⋙ mappingSimplicialSetContraFunctor W).obj i ≅
      ((prodHom Jᵒᵖ (op j)).obj (mappingSimplicialSet C W)).obj i := by
  let D : Discrete (j ⟶ i.unop) ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
    Discrete.functor (fun _ ↦ C)
  have hc : IsColimit (colimit.cocone D) := colimit.isColimit D
  let hL : IsLimit ((mappingSimplicialSetContraFunctor W).mapCone (colimit.cocone D).op) :=
    isLimit_mappingSimplicialSet_of_isColimit hc W
  let t : Cone (Discrete.functor (fun _ : i ⟶ op j ↦ mappingSimplicialSet C W)) :=
    { pt := mappingSimplicialSet ((freeObj j C).obj i.unop) W
      π :=
        { app := fun ⟨f⟩ ↦ mappingSimplicialSetPrecomp
            (Limits.Sigma.ι (fun _ : j ⟶ i.unop ↦ C) f.unop) W
          naturality := fun ⟨f₁⟩ ⟨f₂⟩ α ↦ by
            have h : f₁ = f₂ := Discrete.eq_of_hom α
            subst h
            have hα : α = 𝟙 _ := Subsingleton.elim _ _
            subst hα
            simp } }
  let toCone (s : Cone (Discrete.functor (fun _ : i ⟶ op j ↦ mappingSimplicialSet C W))) :
      Cone (D.op ⋙ mappingSimplicialSetContraFunctor W) :=
    { pt := s.pt
      π :=
        { app := fun f ↦ s.π.app ⟨f.unop.as.op⟩
          naturality := fun f₁ f₂ α ↦ by
            have h : f₁ = f₂ := by
              rcases f₁ with ⟨⟨a₁⟩⟩; rcases f₂ with ⟨⟨a₂⟩⟩
              have := Discrete.eq_of_hom α.unop; subst this; rfl
            subst h
            have hα : α = 𝟙 _ := Subsingleton.elim _ _
            subst hα
            simp only [Functor.const_obj_map, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }
  let ht : IsLimit t :=
    { lift := fun s ↦ hL.lift (toCone s)
      fac := fun s ⟨f⟩ ↦ hL.fac (toCone s) (op ⟨f.unop⟩)
      uniq := fun s m hm ↦ hL.uniq (toCone s) m (fun f ↦ hm ⟨f.unop.as.op⟩) }
  exact ht.conePointUniqueUpToIso (limit.isLimit _)

private theorem mappingFreeObjIsoApp_hom_π {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (j : J) (C W : ChainComplex (ModuleCat.{u} k) ℤ) (i : Jᵒᵖ) (g : i ⟶ op j) :
    (mappingFreeObjIsoApp j C W i).hom ≫
      Limits.Pi.π (fun _ : i ⟶ op j ↦ mappingSimplicialSet C W) g =
    mappingSimplicialSetPrecomp (Limits.Sigma.ι (fun _ : j ⟶ i.unop ↦ C) g.unop) W :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (limit.isLimit _) (Discrete.mk g)

/-- Applying `mappingSimplicialSet (-, W)` to `freeObj j C` recovers `(prodHom Jᵒᵖ (op j)).obj
(mappingSimplicialSet C W)`, naturally in `C`. -/
private def mappingFreeObjIso {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (j : J) (C W : ChainComplex (ModuleCat.{u} k) ℤ) :
    ((freeObj j C).op ⋙ mappingSimplicialSetContraFunctor W) ≅
      (prodHom Jᵒᵖ (op j)).obj (mappingSimplicialSet C W) := by
  refine NatIso.ofComponents (mappingFreeObjIsoApp j C W) fun {i₁ i₂} f ↦ ?_
  apply Limits.Pi.hom_ext; intro g
  dsimp only [prodHom]
  simp only [Category.assoc, Limits.Pi.lift_comp_π]
  rw [mappingFreeObjIsoApp_hom_π, mappingFreeObjIsoApp_hom_π]
  have h1 : mappingSimplicialSetPrecomp ((freeObj j C).map f.unop) W ≫
      mappingSimplicialSetPrecomp (Limits.Sigma.ι (fun _ : j ⟶ i₂.unop ↦ C) g.unop) W =
    mappingSimplicialSetPrecomp (Limits.Sigma.ι (fun _ : j ⟶ i₂.unop ↦ C) g.unop ≫
      (freeObj j C).map f.unop) W := by
    dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
    rw [← Functor.whiskerRight_comp, mappingSimplicialPrecomp_comp]
  have h2 : Limits.Sigma.ι (fun _ : j ⟶ i₂.unop ↦ C) g.unop ≫ (freeObj j C).map f.unop =
      Limits.Sigma.ι (fun _ : j ⟶ i₁.unop ↦ C) (f ≫ g).unop := by
    dsimp only [freeObj]; rw [Limits.Sigma.ι_comp_desc]; rfl
  exact h1.trans (congrArg (fun u ↦ mappingSimplicialSetPrecomp u W) h2)

private theorem mappingFreeObjIso_naturality {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (j : J) {C D : ChainComplex (ModuleCat.{u} k) ℤ} (φ : C ⟶ D)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    Functor.whiskerRight (NatTrans.op (freeObjMap j φ)) (mappingSimplicialSetContraFunctor W) ≫
      (mappingFreeObjIso j C W).hom =
    (mappingFreeObjIso j D W).hom ≫
      (prodHom Jᵒᵖ (op j)).map (mappingSimplicialSetPrecomp φ W) := by
  ext i : 2; apply Limits.Pi.hom_ext; intro g
  dsimp only [prodHom]
  simp only [mappingFreeObjIso, NatIso.ofComponents_hom_app, Functor.whiskerRight_app,
    NatTrans.op_app, NatTrans.comp_app, Category.assoc, Limits.Pi.map_π]
  rw [mappingFreeObjIsoApp_hom_π, ← Category.assoc, mappingFreeObjIsoApp_hom_π]
  have hL : mappingSimplicialSetPrecomp ((freeObjMap j φ).app i.unop) W ≫
      mappingSimplicialSetPrecomp (Limits.Sigma.ι (fun _ : j ⟶ i.unop ↦ C) g.unop) W =
    mappingSimplicialSetPrecomp (Limits.Sigma.ι (fun _ : j ⟶ i.unop ↦ C) g.unop ≫
      (freeObjMap j φ).app i.unop) W := by
    dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
    rw [← Functor.whiskerRight_comp, mappingSimplicialPrecomp_comp]
  have hR : mappingSimplicialSetPrecomp (Limits.Sigma.ι (fun _ : j ⟶ i.unop ↦ D) g.unop) W ≫
      mappingSimplicialSetPrecomp φ W =
    mappingSimplicialSetPrecomp (φ ≫ Limits.Sigma.ι (fun _ : j ⟶ i.unop ↦ D) g.unop) W := by
    dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
    rw [← Functor.whiskerRight_comp, mappingSimplicialPrecomp_comp]
  exact hL.trans ((congrArg (fun u ↦ mappingSimplicialSetPrecomp u W)
    (Limits.Sigma.ι_map (fun _ : j ⟶ i.unop ↦ φ) g.unop)).trans hR.symm)

/-- Index type for Type-A cells (hitting every cycle of `F.obj j` in degree `n`). -/
private structure CellIdxA {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) : Type u where
  j : J
  n : ℤ
  z : (F.obj j).X n
  hz : ((F.obj j).d n (n - 1)).hom z = 0

/-- Index type for Type-B cells (filling every relative cycle of `p : Q ⟶ F`). -/
private structure CellIdxB {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F) : Type u where
  j : J
  n : ℤ
  z : (Q.obj j).X n
  hz : ((Q.obj j).d n (n - 1)).hom z = 0
  b : (F.obj j).X (n + 1)
  hb : ((F.obj j).d (n + 1) n).hom b = ((p.app j).f n).hom z

/-- Left leg of the Type-B cell attachment span for `p : Q ⟶ F`. -/
private abbrev cellStepLeft {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F) :
    (∐ fun β : CellIdxB p ↦ freeObj β.j (sphereComplex k β.n)) ⟶ Q :=
  Limits.Sigma.desc (fun β : CellIdxB p ↦ freeObjDesc β.j (sphereMapOfCycle β.n β.z β.hz))

/-- Right leg of the Type-B cell attachment span for `p : Q ⟶ F`. -/
private abbrev cellStepRight {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F) :
    (∐ fun β : CellIdxB p ↦ freeObj β.j (sphereComplex k β.n)) ⟶
      (∐ fun β : CellIdxB p ↦ freeObj β.j (diskComplex k β.n)) :=
  Limits.Sigma.map (fun β : CellIdxB p ↦ freeObjMap β.j (sphereToDisk k β.n))

/-- One relative-cycle killing pushout step `Q ⟶ Q'` over `F`. -/
private abbrev cellStepObj {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F) :
    J ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
  pushout (cellStepLeft p) (cellStepRight p)

private abbrev cellStepInl {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F) :
    Q ⟶ cellStepObj p :=
  pushout.inl (cellStepLeft p) (cellStepRight p)

private def cellStepProj {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F) :
    cellStepObj p ⟶ F :=
  pushout.desc p
    (Limits.Sigma.desc (fun β : CellIdxB p ↦ freeObjDesc β.j (diskMapOfElem β.n β.b)))
    (by
      apply Limits.Sigma.hom_ext; intro β
      simp only [cellStepLeft, cellStepRight, Limits.Sigma.ι_comp_desc_assoc,
        Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
      rw [freeObjMap_comp_freeObjDesc, sphereToDisk_comp_diskMapOfElem]
      ext i : 2; apply Limits.Sigma.hom_ext; intro g
      simp only [NatTrans.comp_app, freeObjDesc, Limits.Sigma.ι_comp_desc_assoc,
        Limits.Sigma.ι_comp_desc, Category.assoc]
      rw [p.naturality g, ← Category.assoc]
      congr 1
      apply HomologicalComplex.hom_ext; intro m
      change (sphereMapOfCycle β.n β.z β.hz).f m ≫ (p.app β.j).f m =
        (sphereMapOfCycle β.n (((F.obj β.j).d (β.n + 1) β.n).hom β.b) _).f m
      dsimp only [sphereMapOfCycle]
      by_cases hm : m = β.n
      · subst hm
        simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, Category.assoc]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
        change ((p.app β.j).f β.n).hom
          (((eqToHom (by dsimp only [sphereComplex]; simp) :
            (sphereComplex k β.n).X β.n ⟶ ModuleCat.of k k).hom r) • β.z) =
          ((eqToHom (by dsimp only [sphereComplex]; simp) :
            (sphereComplex k β.n).X β.n ⟶ ModuleCat.of k k).hom r) • ((F.obj β.j).d (β.n + 1) β.n).hom β.b
        rw [map_smul, β.hb]
      · simp [hm])

private theorem cellStepInl_proj {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F) :
    cellStepInl p ≫ cellStepProj p = p :=
  pushout.inl_desc _ _ _

/-- The `m`-th stage of the `ℕ`-step projective cell replacement of `F` over `F`:
stage `0` is `(Functor.const J).obj 0`, stage `1` is `∐_{α : CellIdxA F} freeObj α.j (S^{α.n})`,
and stage `m + 2` is `cellStepObj` of stage `m + 1`. -/
private def cellStage {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) (m : ℕ) :
    Σ Q : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ, (Q ⟶ F) :=
  match m with
  | 0 => ⟨(Functor.const J).obj 0, 0⟩
  | 1 =>
    ⟨∐ fun α : CellIdxA F ↦ freeObj α.j (sphereComplex k α.n),
      Limits.Sigma.desc (fun α : CellIdxA F ↦ freeObjDesc α.j (sphereMapOfCycle α.n α.z α.hz))⟩
  | m + 2 =>
    let prev := cellStage F (m + 1)
    ⟨cellStepObj prev.2, cellStepProj prev.2⟩

private def cellStageTransition {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) (m : ℕ) :
    (cellStage F m).1 ⟶ (cellStage F (m + 1)).1 :=
  match m with
  | 0 => 0
  | m + 1 => cellStepInl (cellStage F (m + 1)).2

private theorem cellStageTransition_proj {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) (m : ℕ) :
    cellStageTransition F m ≫ (cellStage F (m + 1)).2 = (cellStage F m).2 := by
  cases m with
  | zero => exact Limits.zero_comp
  | succ m => exact cellStepInl_proj _

private def cellTowerMap {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) {a b : ℕ} (hab : a ≤ b) :
    (cellStage F a).1 ⟶ (cellStage F b).1 :=
  match b, hab with
  | 0, hab => eqToHom (congrArg (fun n ↦ (cellStage F n).1) (Nat.le_zero.mp hab))
  | b + 1, hab =>
    if h : a = b + 1 then eqToHom (congrArg (fun n ↦ (cellStage F n).1) h)
    else cellTowerMap F (Nat.le_of_lt_succ (lt_of_le_of_ne hab h)) ≫ cellStageTransition F b
termination_by b

private theorem cellTowerMap_refl {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) (a : ℕ) :
    cellTowerMap F (le_refl a) = 𝟙 (cellStage F a).1 := by
  cases a with
  | zero => simp [cellTowerMap]
  | succ a => simp [cellTowerMap]

private theorem cellTowerMap_step {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) {a c : ℕ} (hac : a ≤ c) :
    cellTowerMap F (Nat.le_succ_of_le hac) = cellTowerMap F hac ≫ cellStageTransition F c := by
  have hne : a ≠ c + 1 := by omega
  simp [cellTowerMap, hne]

private theorem cellTowerMap_succ {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) (a : ℕ) :
    cellTowerMap F (Nat.le_succ a) = cellStageTransition F a := by
  rw [cellTowerMap_step F (le_refl a), cellTowerMap_refl, Category.id_comp]

private theorem cellTowerMap_comp {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cellTowerMap F (le_trans hab hbc) = cellTowerMap F hab ≫ cellTowerMap F hbc := by
  induction hbc with
  | refl => rw [cellTowerMap_refl, Category.comp_id]
  | @step d hbd ih =>
    rw [cellTowerMap_step F (le_trans hab hbd), ih, cellTowerMap_step F hbd, Category.assoc]

/-- Functor `ℕ ⥤ (J ⥤ ChainComplex (ModuleCat.{u} k) ℤ)` encoding the cell tower `Q_0 → Q_1 → ⋯`,
with object at `m` definitionally equal to `(cellStage F m).1`. -/
private abbrev cellTower {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) :
    ℕ ⥤ (J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) where
  obj m := (cellStage F m).1
  map f := cellTowerMap F (leOfHom f)
  map_id a := cellTowerMap_refl F a
  map_comp f g := cellTowerMap_comp F (leOfHom f) (leOfHom g)

private def cellTowerCocone {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) :
    Cocone (cellTower F) where
  pt := F
  ι :=
    { app := fun m ↦ (cellStage F m).2
      naturality := fun m₁ m₂ f ↦ by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        have h : ∀ {a b : ℕ} (hab : a ≤ b),
            cellTowerMap F hab ≫ (cellStage F b).2 = (cellStage F a).2 := by
          intro a b hab
          induction hab with
          | refl => rw [cellTowerMap_refl, Category.id_comp]
          | @step c hac ih =>
            rw [cellTowerMap_step F hac, Category.assoc, cellStageTransition_proj, ih]
        exact h (leOfHom f) }

private def mappingCoprodIsoApp {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {ι : Type u} (G : ι → (J ⥤ ChainComplex (ModuleCat.{u} k) ℤ))
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (i : Jᵒᵖ) :
    ((∐ G).op ⋙ mappingSimplicialSetContraFunctor W).obj i ≅
      (∏ᶜ (fun a : ι ↦ (G a).op ⋙ mappingSimplicialSetContraFunctor W)).obj i := by
  let M := mappingSimplicialSetContraFunctor W
  have hEv : IsColimit (((evaluation J _).obj i.unop).mapCocone
      (colimit.cocone (Discrete.functor G))) :=
    isColimitOfPreserves ((evaluation J _).obj i.unop) (colimit.isColimit _)
  have hLim := isLimit_mappingSimplicialSet_of_isColimit hEv W
  let t : Cone (Discrete.functor fun a : ι ↦ ((G a).op ⋙ M).obj i) :=
    { pt := ((∐ G).op ⋙ M).obj i
      π :=
        { app := fun ⟨a⟩ ↦ M.map ((Limits.Sigma.ι G a).app i.unop).op
          naturality := fun ⟨a⟩ ⟨b⟩ α ↦ by
            have h := Discrete.eq_of_hom α; subst h
            have hα : α = 𝟙 _ := Subsingleton.elim _ _; subst hα
            simp } }
  let toCone (s : Cone (Discrete.functor fun a : ι ↦ ((G a).op ⋙ M).obj i)) :
      Cone (((Discrete.functor G ⋙ (evaluation J _).obj i.unop)).op ⋙ M) :=
    { pt := s.pt
      π :=
        { app := fun a ↦ s.π.app ⟨a.unop.as⟩
          naturality := fun a₁ a₂ α ↦ by
            have h : a₁ = a₂ := by
              rcases a₁ with ⟨⟨x₁⟩⟩; rcases a₂ with ⟨⟨x₂⟩⟩
              have := Discrete.eq_of_hom α.unop; subst this; rfl
            subst h
            have hα : α = 𝟙 _ := Subsingleton.elim _ _; subst hα
            simp only [Functor.const_obj_map, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }
  let ht : IsLimit t :=
    { lift := fun s ↦ hLim.lift (toCone s)
      fac := fun s ⟨a⟩ ↦ hLim.fac (toCone s) (op ⟨a⟩)
      uniq := fun s m hm ↦ hLim.uniq (toCone s) m (fun a ↦ hm ⟨a.unop.as⟩) }
  let hEvLim : IsLimit (((evaluation Jᵒᵖ SSet.{u}).obj i).mapCone
      (limit.cone (Discrete.functor fun a : ι ↦ (G a).op ⋙ M))) :=
    isLimitOfPreserves ((evaluation Jᵒᵖ SSet.{u}).obj i) (limit.isLimit _)
  let tProd : Cone (Discrete.functor fun a : ι ↦ ((G a).op ⋙ M).obj i) :=
    { pt := (∏ᶜ (fun a : ι ↦ (G a).op ⋙ M)).obj i
      π :=
        { app := fun ⟨a⟩ ↦ (Limits.Pi.π (fun a : ι ↦ (G a).op ⋙ M) a).app i
          naturality := fun ⟨a⟩ ⟨b⟩ α ↦ by
            have h := Discrete.eq_of_hom α; subst h
            have hα : α = 𝟙 _ := Subsingleton.elim _ _; subst hα
            simp only [Functor.const_obj_map, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }
  let toProdCone (s : Cone (Discrete.functor fun a : ι ↦ ((G a).op ⋙ M).obj i)) :
      Cone ((Discrete.functor fun a : ι ↦ (G a).op ⋙ M) ⋙
        (evaluation Jᵒᵖ SSet.{u}).obj i) :=
    { pt := s.pt
      π :=
        { app := fun ⟨a⟩ ↦ s.π.app ⟨a⟩
          naturality := fun ⟨a⟩ ⟨b⟩ α ↦ by
            have h := Discrete.eq_of_hom α; subst h
            have hα : α = 𝟙 _ := Subsingleton.elim _ _; subst hα
            simp only [Functor.const_obj_map, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }
  let htProd : IsLimit tProd :=
    { lift := fun s ↦ hEvLim.lift (toProdCone s)
      fac := fun s ⟨a⟩ ↦ hEvLim.fac (toProdCone s) ⟨a⟩
      uniq := fun s m hm ↦ hEvLim.uniq (toProdCone s) m (fun ⟨a⟩ ↦ hm ⟨a⟩) }
  exact ht.conePointUniqueUpToIso htProd

private theorem mappingCoprodIsoApp_hom_π {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {ι : Type u} (G : ι → (J ⥤ ChainComplex (ModuleCat.{u} k) ℤ))
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (i : Jᵒᵖ) (a : ι) :
    (mappingCoprodIsoApp G W i).hom ≫
      (Limits.Pi.π (fun a : ι ↦ (G a).op ⋙ mappingSimplicialSetContraFunctor W) a).app i =
    (mappingSimplicialSetContraFunctor W).map ((Limits.Sigma.ι G a).app i.unop).op :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk a)

/-- Applying `mappingSimplicialSet (-, W)` converts a coproduct of `J`-diagrams into a product. -/
private def mappingCoprodIso {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {ι : Type u} (G : ι → (J ⥤ ChainComplex (ModuleCat.{u} k) ℤ))
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    ((∐ G).op ⋙ mappingSimplicialSetContraFunctor W) ≅
      ∏ᶜ (fun a : ι ↦ (G a).op ⋙ mappingSimplicialSetContraFunctor W) := by
  let M := mappingSimplicialSetContraFunctor W
  refine NatIso.ofComponents (mappingCoprodIsoApp G W) (fun {i₁ i₂} f ↦ ?_)
  have hEvLim : IsLimit (((evaluation Jᵒᵖ SSet.{u}).obj i₂).mapCone
      (limit.cone (Discrete.functor fun a : ι ↦ (G a).op ⋙ M))) :=
    isLimitOfPreserves ((evaluation Jᵒᵖ SSet.{u}).obj i₂) (limit.isLimit _)
  apply hEvLim.hom_ext; intro ⟨a⟩
  let πa : (∏ᶜ (fun a : ι ↦ (G a).op ⋙ M)) ⟶ ((G a).op ⋙ M) :=
    Limits.Pi.π (fun a : ι ↦ (G a).op ⋙ M) a
  dsimp only [Functor.mapCone_π_app, limit.cone_π]
  change (((∐ G).op ⋙ M).map f ≫ (mappingCoprodIsoApp G W i₂).hom) ≫ πa.app i₂ =
    ((mappingCoprodIsoApp G W i₁).hom ≫ (∏ᶜ (fun a : ι ↦ (G a).op ⋙ M)).map f) ≫ πa.app i₂
  rw [Category.assoc, mappingCoprodIsoApp_hom_π]
  rw [Category.assoc, πa.naturality f, ← Category.assoc, mappingCoprodIsoApp_hom_π]
  dsimp only [Functor.comp_map, Functor.op_map]
  rw [← M.map_comp, ← M.map_comp, ← op_comp, ← op_comp]
  congr 2
  exact ((Limits.Sigma.ι G a).naturality f.unop).symm

private theorem injectiveFibrations_cellTower_step_zero {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    injectiveFibrations Jᵒᵖ SSet.{u}
      (Functor.whiskerRight (NatTrans.op (cellStageTransition F 0))
        (mappingSimplicialSetContraFunctor W)) := by
  let M := mappingSimplicialSetContraFunctor W
  let G (α : CellIdxA F) : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
    freeObj α.j (sphereComplex k α.n)
  let eDom : ((cellStage F 1).1.op ⋙ M) ≅
      ∏ᶜ (fun α : CellIdxA F ↦ (prodHom Jᵒᵖ (op α.j)).obj (mappingSimplicialSet (sphereComplex k α.n) W)) :=
    mappingCoprodIso G W ≪≫ Limits.Pi.mapIso (fun α ↦ mappingFreeObjIso α.j (sphereComplex k α.n) W)
  let h0 : IsTerminal ((cellStage F 0).1.op ⋙ M) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ { app := fun i ↦ (isTerminal_mappingSimplicialSet_zero W).from (X.obj i)
                 naturality := fun _ _ _ ↦ (isTerminal_mappingSimplicialSet_zero W).hom_ext _ _ })
      (fun X f ↦ by ext i : 2; exact (isTerminal_mappingSimplicialSet_zero W).hom_ext _ _)
  let hP : IsTerminal (∏ᶜ (fun α : CellIdxA F ↦
      (prodHom Jᵒᵖ (op α.j)).obj (mappingSimplicialSet (0 : ChainComplex (ModuleCat.{u} k) ℤ) W))) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ Limits.Pi.lift fun α ↦
        { app := fun i ↦ Limits.Pi.lift fun _ ↦ (isTerminal_mappingSimplicialSet_zero W).from (X.obj i)
          naturality := fun _ _ _ ↦ by
            apply Limits.Pi.hom_ext; intro _; exact (isTerminal_mappingSimplicialSet_zero W).hom_ext _ _ })
      (fun X f ↦ by
        apply Limits.Pi.hom_ext; intro α; ext i : 2; apply Limits.Pi.hom_ext; intro _
        exact (isTerminal_mappingSimplicialSet_zero W).hom_ext _ _)
  let eCod : ((cellStage F 0).1.op ⋙ M) ≅
      ∏ᶜ (fun α : CellIdxA F ↦ (prodHom Jᵒᵖ (op α.j)).obj (mappingSimplicialSet (0 : ChainComplex (ModuleCat.{u} k) ℤ) W)) :=
    h0.uniqueUpToIso hP
  have hcomm : Functor.whiskerRight (NatTrans.op (cellStageTransition F 0)) M =
      eDom.hom ≫ Limits.Pi.map (fun α : CellIdxA F ↦
        (prodHom Jᵒᵖ (op α.j)).map (mappingSimplicialSetPrecomp (0 : 0 ⟶ sphereComplex k α.n) W)) ≫
      eCod.inv :=
    h0.hom_ext _ _
  rw [hcomm]
  refine injectiveFibrations_comp (injectiveFibrations_of_isIso eDom.hom)
    (injectiveFibrations_comp (injectiveFibrations_piMap _ (fun α ↦ ?_))
      (injectiveFibrations_of_isIso eCod.inv))
  have : Fibration (mappingSimplicialSetPrecomp (0 : 0 ⟶ sphereComplex k α.n) W) := by
    apply fibration_doldKan_gamma_map
    intro p y
    refine ⟨0, ?_⟩
    apply (addEquivOfIso (truncatedHomSuccIsoCochain (0 : ChainComplex (ModuleCat.{u} k) ℤ) W p)).injective
    apply CochainComplex.HomComplex.Cochain.ext; intro a b hab
    exact ((HomologicalComplex.eval (ModuleCat.{u} k) (.down ℤ) (-a)).map_isZero
      (Limits.isZero_zero (ChainComplex (ModuleCat.{u} k) ℤ))).eq_of_src _ _
  exact injectiveFibrations_prodHom (op α.j) _

private theorem mappingCoprodIso_naturality_pi {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] {α : Type u}
    (A B : α → (J ⥤ ChainComplex (ModuleCat.{u} k) ℤ)) (φ : ∀ a, A a ⟶ B a)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (a : α) :
    Functor.whiskerRight (NatTrans.op (Limits.Sigma.map φ)) (mappingSimplicialSetContraFunctor W) ≫
      (mappingCoprodIso A W).hom ≫
        Limits.Pi.π (fun a' ↦ (A a').op ⋙ mappingSimplicialSetContraFunctor W) a =
    (mappingCoprodIso B W).hom ≫
      Limits.Pi.π (fun a' ↦ (B a').op ⋙ mappingSimplicialSetContraFunctor W) a ≫
        Functor.whiskerRight (NatTrans.op (φ a)) (mappingSimplicialSetContraFunctor W) := by
  let M := mappingSimplicialSetContraFunctor W
  ext i : 2
  change M.map ((Limits.Sigma.map φ).app i.unop).op ≫
      ((mappingCoprodIsoApp A W i).hom ≫
        (Limits.Pi.π (fun a' ↦ (A a').op ⋙ M) a).app i) =
    ((mappingCoprodIsoApp B W i).hom ≫
      (Limits.Pi.π (fun a' ↦ (B a').op ⋙ M) a).app i) ≫
      M.map ((φ a).app i.unop).op
  rw [mappingCoprodIsoApp_hom_π, mappingCoprodIsoApp_hom_π,
    ← M.map_comp, ← M.map_comp, ← op_comp, ← op_comp]
  exact congrArg (M.map ∘ Opposite.op)
    (NatTrans.congr_app (Limits.Sigma.ι_map φ a) i.unop)

private theorem cellStepRight_whisker_comm {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    let M := mappingSimplicialSetContraFunctor W
    let eD : ((∐ fun β : CellIdxB p ↦ freeObj β.j (diskComplex k β.n)).op ⋙ M) ≅
        ∏ᶜ (fun β : CellIdxB p ↦ (prodHom Jᵒᵖ (op β.j)).obj (mappingSimplicialSet (diskComplex k β.n) W)) :=
      mappingCoprodIso _ W ≪≫ Limits.Pi.mapIso (fun β ↦ mappingFreeObjIso β.j (diskComplex k β.n) W)
    let eS : ((∐ fun β : CellIdxB p ↦ freeObj β.j (sphereComplex k β.n)).op ⋙ M) ≅
        ∏ᶜ (fun β : CellIdxB p ↦ (prodHom Jᵒᵖ (op β.j)).obj (mappingSimplicialSet (sphereComplex k β.n) W)) :=
      mappingCoprodIso _ W ≪≫ Limits.Pi.mapIso (fun β ↦ mappingFreeObjIso β.j (sphereComplex k β.n) W)
    Functor.whiskerRight (NatTrans.op (cellStepRight p)) M =
      eD.hom ≫ Limits.Pi.map (fun β : CellIdxB p ↦
        (prodHom Jᵒᵖ (op β.j)).map (mappingSimplicialSetPrecomp (sphereToDisk k β.n) W)) ≫
      eS.inv := by
  intro M eD eS
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply Limits.Pi.hom_ext; intro β
  dsimp only [eD, eS, Iso.trans_hom]
  rw [Category.assoc, Category.assoc, Category.assoc, Limits.Pi.map_π]
  have hPiIso : ∀ {α : Type u} {A B : α → (Jᵒᵖ ⥤ SSet.{u})} (e : ∀ a, A a ≅ B a) (a : α),
      (Limits.Pi.mapIso e).hom ≫ Limits.Pi.π B a = Limits.Pi.π A a ≫ (e a).hom :=
    fun e a ↦ by simp [Limits.Pi.mapIso]
  have hD : (Limits.Pi.mapIso fun β : CellIdxB p ↦ mappingFreeObjIso β.j (diskComplex k β.n) W).hom ≫
      Limits.Pi.π (fun β : CellIdxB p ↦ (prodHom Jᵒᵖ (op β.j)).obj (mappingSimplicialSet (diskComplex k β.n) W)) β =
      Limits.Pi.π (fun β : CellIdxB p ↦ (freeObj β.j (diskComplex k β.n)).op ⋙ M) β ≫
        (mappingFreeObjIso β.j (diskComplex k β.n) W).hom :=
    hPiIso _ β
  have hS : (Limits.Pi.mapIso fun β : CellIdxB p ↦ mappingFreeObjIso β.j (sphereComplex k β.n) W).hom ≫
      Limits.Pi.π (fun β : CellIdxB p ↦ (prodHom Jᵒᵖ (op β.j)).obj (mappingSimplicialSet (sphereComplex k β.n) W)) β =
      Limits.Pi.π (fun β : CellIdxB p ↦ (freeObj β.j (sphereComplex k β.n)).op ⋙ M) β ≫
        (mappingFreeObjIso β.j (sphereComplex k β.n) W).hom :=
    hPiIso _ β
  rw [hS, Category.assoc (mappingCoprodIso _ W).hom,
    ← Category.assoc (Limits.Pi.mapIso _).hom, hD, Category.assoc]
  have hnatβ := mappingFreeObjIso_naturality β.j (sphereToDisk k β.n) W
  rw [← hnatβ, ← Category.assoc (Limits.Pi.π _ β),
    ← Category.assoc (mappingCoprodIso _ W).hom,
    ← Category.assoc (Functor.whiskerRight _ M),
    ← Category.assoc (mappingCoprodIso _ W).hom]
  have hCop := mappingCoprodIso_naturality_pi
    (fun β' : CellIdxB p ↦ freeObj β'.j (sphereComplex k β'.n))
    (fun β' : CellIdxB p ↦ freeObj β'.j (diskComplex k β'.n))
    (fun β' : CellIdxB p ↦ freeObjMap β'.j (sphereToDisk k β'.n)) W β
  exact congrArg (· ≫ (mappingFreeObjIso β.j (sphereComplex k β.n) W).hom) hCop

private theorem injectiveFibrations_cellTower_step_succ {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    injectiveFibrations Jᵒᵖ SSet.{u}
      (Functor.whiskerRight (NatTrans.op (cellStepInl p))
        (mappingSimplicialSetContraFunctor W)) := by
  let M := mappingSimplicialSetContraFunctor W
  let fS := cellStepLeft p
  let gSD := cellStepRight p
  have hpo : IsPushout fS gSD (pushout.inl fS gSD) (pushout.inr fS gSD) :=
    IsPushout.of_hasPushout fS gSD
  have hpt : ∀ i : Jᵒᵖ, IsPullback
      ((Functor.whiskerRight (NatTrans.op (cellStepInl p)) M).app i)
      ((Functor.whiskerRight (NatTrans.op (pushout.inr fS gSD)) M).app i)
      ((Functor.whiskerRight (NatTrans.op fS) M).app i)
      ((Functor.whiskerRight (NatTrans.op gSD) M).app i) := fun i ↦ by
    have hpo_i : IsPushout (fS.app i.unop) (gSD.app i.unop)
        ((pushout.inl fS gSD).app i.unop) ((pushout.inr fS gSD).app i.unop) :=
      hpo.map ((evaluation J _).obj i.unop)
    have : HasColimitsOfSize.{0, 0} (ModuleCat.{u} k) := hasColimitsOfSizeShrink.{0, 0, u, u} _
    have : PreservesLimitsOfShape WalkingSpanᵒᵖ (forget AddCommGrpCat.{u}) :=
      preservesLimitsOfShape_of_equiv AsSmall.equiv.{0, 0, u}.op.symm (forget AddCommGrpCat.{u})
    have hlim := isLimit_mappingSimplicialSet_of_isColimit hpo_i.isColimit W
    let toCone (s : PullbackCone ((Functor.whiskerRight (NatTrans.op fS) M).app i)
        ((Functor.whiskerRight (NatTrans.op gSD) M).app i)) :
        Cone ((span (fS.app i.unop) (gSD.app i.unop)).op ⋙ M) :=
      { pt := s.pt
        π :=
          { app := fun x ↦ match x with
              | Opposite.op WalkingSpan.left => s.fst
              | Opposite.op WalkingSpan.right => s.snd
              | Opposite.op WalkingSpan.zero => s.fst ≫ M.map (fS.app i.unop).op
            naturality := fun x y α ↦ by
              rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases α with ⟨α⟩
              change WalkingSpan.Hom y x at α
              cases α with
              | id => simp
              | init j =>
                cases j
                · simp
                · simp; exact s.condition } }
    refine ⟨⟨by
      dsimp only [Functor.whiskerRight_app, NatTrans.op_app]
      rw [← M.map_comp, ← M.map_comp, ← op_comp, ← op_comp]
      congr 2; exact hpo_i.w⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ hlim.lift (toCone s))
        (fun s ↦ hlim.fac (toCone s) (Opposite.op WalkingSpan.left))
        (fun s ↦ hlim.fac (toCone s) (Opposite.op WalkingSpan.right))
        (fun s u h1 h2 ↦ hlim.uniq (toCone s) u (fun x ↦ by
          rcases x with ⟨x⟩
          rcases x with _ | (_ | _)
          · change u ≫ M.map (fS.app i.unop ≫ (pushout.inl fS gSD).app i.unop).op =
              s.fst ≫ M.map (fS.app i.unop).op
            have hfl : M.map ((pushout.inl fS gSD).app i.unop).op ≫ M.map (fS.app i.unop).op =
                M.map (fS.app i.unop ≫ (pushout.inl fS gSD).app i.unop).op := by
              rw [← M.map_comp, ← op_comp]
            rw [← hfl, ← Category.assoc]
            exact congrArg (· ≫ M.map (fS.app i.unop).op) h1
          · exact h1
          · exact h2))⟩⟩
  have hpb : IsPullback
      (Functor.whiskerRight (NatTrans.op (cellStepInl p)) M)
      (Functor.whiskerRight (NatTrans.op (pushout.inr fS gSD)) M)
      (Functor.whiskerRight (NatTrans.op fS) M)
      (Functor.whiskerRight (NatTrans.op gSD) M) :=
    ⟨⟨by ext i : 2; exact (hpt i).w⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s ↦
          { app := fun i ↦ (hpt i).lift (s.fst.app i) (s.snd.app i)
              (NatTrans.congr_app s.condition i)
            naturality := fun i₁ i₂ α ↦ by
              apply (hpt i₂).hom_ext
              · rw [Category.assoc, (hpt i₂).lift_fst, Category.assoc,
                  (Functor.whiskerRight (NatTrans.op (cellStepInl p)) M).naturality α,
                  ← Category.assoc, (hpt i₁).lift_fst, s.fst.naturality α]
              · rw [Category.assoc, (hpt i₂).lift_snd, Category.assoc,
                  (Functor.whiskerRight (NatTrans.op (pushout.inr fS gSD)) M).naturality α,
                  ← Category.assoc, (hpt i₁).lift_snd, s.snd.naturality α] })
        (fun s ↦ by ext i : 2; exact (hpt i).lift_fst _ _ _)
        (fun s ↦ by ext i : 2; exact (hpt i).lift_snd _ _ _)
        (fun s u h1 h2 ↦ by
          ext i : 2; apply (hpt i).hom_ext
          · rw [(hpt i).lift_fst]; exact NatTrans.congr_app h1 i
          · rw [(hpt i).lift_snd]; exact NatTrans.congr_app h2 i)⟩⟩
  apply injectiveFibrations_of_isPullback hpb
  let eD : ((∐ fun β : CellIdxB p ↦ freeObj β.j (diskComplex k β.n)).op ⋙ M) ≅
      ∏ᶜ (fun β : CellIdxB p ↦ (prodHom Jᵒᵖ (op β.j)).obj (mappingSimplicialSet (diskComplex k β.n) W)) :=
    mappingCoprodIso _ W ≪≫ Limits.Pi.mapIso (fun β ↦ mappingFreeObjIso β.j (diskComplex k β.n) W)
  let eS : ((∐ fun β : CellIdxB p ↦ freeObj β.j (sphereComplex k β.n)).op ⋙ M) ≅
      ∏ᶜ (fun β : CellIdxB p ↦ (prodHom Jᵒᵖ (op β.j)).obj (mappingSimplicialSet (sphereComplex k β.n) W)) :=
    mappingCoprodIso _ W ≪≫ Limits.Pi.mapIso (fun β ↦ mappingFreeObjIso β.j (sphereComplex k β.n) W)
  rw [cellStepRight_whisker_comm p W]
  refine injectiveFibrations_comp (injectiveFibrations_of_isIso eD.hom)
    (injectiveFibrations_comp (injectiveFibrations_piMap _ (fun β ↦ ?_))
      (injectiveFibrations_of_isIso eS.inv))
  have : Fibration (mappingSimplicialSetPrecomp (sphereToDisk k β.n) W) :=
    fibration_mappingSimplicialSetPrecomp_sphereToDisk β.n W
  exact injectiveFibrations_prodHom (op β.j) _

/-- Applying `mappingSimplicialSet (-, W)` to the cell tower produces a tower of injective
fibrations in `Jᵒᵖ ⥤ SSet.{u}`. -/
private theorem injectiveFibrations_cellTower_step {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) (m : ℕ) :
    injectiveFibrations Jᵒᵖ SSet.{u}
      (Functor.whiskerRight (NatTrans.op (cellStageTransition F m))
        (mappingSimplicialSetContraFunctor W)) := by
  cases m with
  | zero => exact injectiveFibrations_cellTower_step_zero F W
  | succ m => exact injectiveFibrations_cellTower_step_succ (cellStage F (m + 1)).2 W

/-- The disk cell attached at stage `m + 1` for `β : CellIdxB (cellStage F m).2` bounds the
image of `β.z` under `cellStageTransition F m`. -/
private theorem cellStage_disk_boundary {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {Q F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (p : Q ⟶ F) (β : CellIdxB p) :
    let ιD : diskComplex k β.n ⟶ (cellStepObj p).obj β.j :=
      Limits.Sigma.ι (fun _ : β.j ⟶ β.j ↦ diskComplex k β.n) (𝟙 β.j) ≫
        (Limits.Sigma.ι (fun β' : CellIdxB p ↦
          freeObj β'.j (diskComplex k β'.n)) β).app β.j ≫
        (pushout.inr (cellStepLeft p) (cellStepRight p)).app β.j
    let oneD : (diskComplex k β.n).X (β.n + 1) :=
      (eqToHom (by dsimp only [diskComplex]; simp) :
        ModuleCat.of k k ⟶ (diskComplex k β.n).X (β.n + 1)).hom (1 : k)
    (((cellStepObj p).obj β.j).d (β.n + 1) β.n).hom ((ιD.f (β.n + 1)).hom oneD) =
      (((cellStepInl p).app β.j).f β.n).hom β.z := by
  intro ιD oneD
  have hcommD := ConcreteCategory.congr_hom (ιD.comm (β.n + 1) β.n) oneD
  change (((cellStepObj p).obj β.j).d (β.n + 1) β.n).hom ((ιD.f (β.n + 1)).hom oneD) =
    (ιD.f β.n).hom (((diskComplex k β.n).d (β.n + 1) β.n).hom oneD) at hcommD
  rw [hcommD]
  have hpo : sphereToDisk k β.n ≫ ιD =
      sphereMapOfCycle β.n β.z β.hz ≫ (cellStepInl p).app β.j := by
    dsimp only [ιD]
    have h1 : sphereToDisk k β.n ≫ Limits.Sigma.ι (fun _ : β.j ⟶ β.j ↦ diskComplex k β.n) (𝟙 β.j) =
        Limits.Sigma.ι (fun _ : β.j ⟶ β.j ↦ sphereComplex k β.n) (𝟙 β.j) ≫
          (freeObjMap β.j (sphereToDisk k β.n)).app β.j :=
      (Limits.Sigma.ι_map (fun _ : β.j ⟶ β.j ↦ sphereToDisk k β.n) (𝟙 β.j)).symm
    have h2 : (freeObjMap β.j (sphereToDisk k β.n)).app β.j ≫
        (Limits.Sigma.ι (fun β' : CellIdxB p ↦
          freeObj β'.j (diskComplex k β'.n)) β).app β.j =
        (Limits.Sigma.ι (fun β' : CellIdxB p ↦
          freeObj β'.j (sphereComplex k β'.n)) β).app β.j ≫
        (cellStepRight p).app β.j :=
      (NatTrans.congr_app
        (Limits.Sigma.ι_map (fun β' : CellIdxB p ↦
          freeObjMap β'.j (sphereToDisk k β'.n)) β) β.j).symm
    have h3 : (cellStepRight p).app β.j ≫
        (pushout.inr (cellStepLeft p) (cellStepRight p)).app β.j =
        (cellStepLeft p).app β.j ≫ (cellStepInl p).app β.j :=
      (NatTrans.congr_app (pushout.condition (f := cellStepLeft p)
        (g := cellStepRight p)) β.j).symm
    have h4 : (Limits.Sigma.ι (fun β' : CellIdxB p ↦
          freeObj β'.j (sphereComplex k β'.n)) β).app β.j ≫
        (cellStepLeft p).app β.j =
        (freeObjDesc β.j (sphereMapOfCycle β.n β.z β.hz)).app β.j :=
      NatTrans.congr_app (Limits.Sigma.ι_comp_desc _ β) β.j
    have h5 : Limits.Sigma.ι (fun _ : β.j ⟶ β.j ↦ sphereComplex k β.n) (𝟙 β.j) ≫
        (freeObjDesc β.j (sphereMapOfCycle β.n β.z β.hz)).app β.j =
        sphereMapOfCycle β.n β.z β.hz := by
      dsimp only [freeObjDesc]
      rw [Limits.Sigma.ι_comp_desc, CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← Category.assoc, h1, Category.assoc,
      ← Category.assoc ((freeObjMap β.j (sphereToDisk k β.n)).app β.j), h2,
      Category.assoc, h3,
      ← Category.assoc ((Limits.Sigma.ι (fun β' : CellIdxB p ↦
        freeObj β'.j (sphereComplex k β'.n)) β).app β.j), h4,
      ← Category.assoc, h5]
  let oneS : (sphereComplex k β.n).X β.n :=
    (eqToHom (by dsimp only [sphereComplex]; simp) :
      ModuleCat.of k k ⟶ (sphereComplex k β.n).X β.n).hom (1 : k)
  have hdOne : ((diskComplex k β.n).d (β.n + 1) β.n).hom oneD =
      ((sphereToDisk k β.n).f β.n).hom oneS := by
    dsimp only [oneD, oneS, diskComplex, sphereToDisk]
    simp only [↓reduceDIte, Category.id_comp]
    let d1 : ModuleCat.of k k ⟶
        (if β.n + 1 = β.n ∨ β.n + 1 = β.n + 1 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}) :=
      eqToHom (by simp)
    let d2 : (if β.n + 1 = β.n ∨ β.n + 1 = β.n + 1 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}) ⟶
        ModuleCat.of k k := eqToHom (by simp)
    let d3 : ModuleCat.of k k ⟶
        (if β.n = β.n ∨ β.n = β.n + 1 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}) :=
      eqToHom (by simp)
    let s1 : ModuleCat.of k k ⟶
        (if β.n = β.n then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}) :=
      eqToHom (by simp)
    let s2 : (if β.n = β.n then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}) ⟶
        ModuleCat.of k k := eqToHom (by simp)
    have hL : d1 ≫ d2 ≫ d3 = d3 := by dsimp only [d1, d2, d3]; simp
    have hR : s1 ≫ s2 ≫ d3 = d3 := by dsimp only [s1, s2, d3]; simp
    exact (ConcreteCategory.congr_hom hL (1 : k)).trans (ConcreteCategory.congr_hom hR (1 : k)).symm
  rw [hdOne]
  have hpoVal := ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f β.n) hpo) oneS
  change (ιD.f β.n).hom (((sphereToDisk k β.n).f β.n).hom oneS) =
    (((cellStepInl p).app β.j).f β.n).hom
      (((sphereMapOfCycle β.n β.z β.hz).f β.n).hom oneS) at hpoVal
  rw [hpoVal]
  have honeS : ((sphereMapOfCycle β.n β.z β.hz).f β.n).hom oneS = β.z := by
    dsimp only [sphereMapOfCycle, oneS]
    simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
    let e1 : ModuleCat.of k k ⟶ (sphereComplex k β.n).X β.n :=
      eqToHom (by dsimp only [sphereComplex]; simp)
    let e2 : (sphereComplex k β.n).X β.n ⟶ ModuleCat.of k k :=
      eqToHom (by dsimp only [sphereComplex]; simp)
    have htr : e1 ≫ e2 = 𝟙 (ModuleCat.of k k) := by dsimp only [e1, e2]; simp
    change ((e1 ≫ e2).hom (1 : k)) • β.z = β.z
    rw [htr]; exact one_smul k β.z
  rw [honeS]

/-- The `ℕ`-step cell replacement map `colimit (cellTower F) ⟶ F` is an objectwise
quasi-isomorphism in `ChainComplex (ModuleCat.{u} k) ℤ`. -/
private theorem quasiIso_cellTower_desc_app {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ) (j : J) :
    QuasiIso ((colimit.desc (cellTower F) (cellTowerCocone F)).app j) := by
  let QInf : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ := colimit (cellTower F)
  let pInf : QInf ⟶ F := colimit.desc (cellTower F) (cellTowerCocone F)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hbij : Function.Bijective (HomologicalComplex.homologyMap (pInf.app j) n).hom := by
    let Φ := ((QInf.obj j).sc n).moduleCatHomologyIso.inv ≫
        HomologicalComplex.homologyMap (pInf.app j) n ≫
        ((F.obj j).sc n).moduleCatHomologyIso.hom
    suffices hΦ : Function.Bijective Φ.hom by
      have h1 : IsIso Φ := (ConcreteCategory.isIso_iff_bijective Φ).2 hΦ
      have hEq : HomologicalComplex.homologyMap (pInf.app j) n =
          ((QInf.obj j).sc n).moduleCatHomologyIso.hom ≫ Φ ≫
            ((F.obj j).sc n).moduleCatHomologyIso.inv := by
        simp [Φ, Category.assoc]
      rw [hEq]
      exact ConcreteCategory.bijective_of_isIso _
    have hnext : (ComplexShape.down ℤ).next n = n - 1 := ComplexShape.next_eq' _ (by simp)
    have hprev : (ComplexShape.down ℤ).prev n = n + 1 := ComplexShape.prev_eq' _ (by simp)
    -- Naturality of `moduleCatLeftHomologyData.π` for any chain map `u : A ⟶ B`.
    have hpiNat : ∀ {A B : ChainComplex (ModuleCat.{u} k) ℤ} (u : A ⟶ B)
        (z : LinearMap.ker ((A.sc n).g.hom)) (uz : LinearMap.ker ((B.sc n).g.hom)),
        uz.1 = (u.f n).hom z.1 →
        ((B.sc n).moduleCatHomologyIso.hom.hom
          ((HomologicalComplex.homologyMap u n).hom
            ((A.sc n).moduleCatHomologyIso.inv.hom ((A.sc n).moduleCatLeftHomologyData.π.hom z)))) =
          (B.sc n).moduleCatLeftHomologyData.π.hom uz := by
      intro A B u z uz huz
      let φn := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) (.down ℤ) n).map u
      have hcycEq : (B.sc n).moduleCatCyclesIso.hom.hom
          ((ShortComplex.cyclesMap φn).hom ((A.sc n).moduleCatCyclesIso.inv.hom z)) = uz := by
        apply Subtype.ext
        have hi1 := ConcreteCategory.congr_hom (B.sc n).moduleCatCyclesIso_hom_i
          ((ShortComplex.cyclesMap φn).hom ((A.sc n).moduleCatCyclesIso.inv.hom z))
        have hi2 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φn)
          ((A.sc n).moduleCatCyclesIso.inv.hom z)
        have hi3 := ConcreteCategory.congr_hom (A.sc n).moduleCatCyclesIso_inv_iCycles z
        change ((B.sc n).moduleCatLeftHomologyData.i.hom ((B.sc n).moduleCatCyclesIso.hom.hom _)) = _ at hi1
        change ((B.sc n).iCycles.hom ((ShortComplex.cyclesMap φn).hom _)) =
          (u.f n).hom ((A.sc n).iCycles.hom _) at hi2
        change (A.sc n).iCycles.hom ((A.sc n).moduleCatCyclesIso.inv.hom z) = z.1 at hi3
        exact hi1.trans (hi2.trans ((congrArg (u.f n).hom hi3).trans huz.symm))
      have h1 := ConcreteCategory.congr_hom (A.sc n).moduleCatCyclesIso_inv_π z
      change (A.sc n).homologyπ.hom ((A.sc n).moduleCatCyclesIso.inv.hom z) =
        (A.sc n).moduleCatHomologyIso.inv.hom ((A.sc n).moduleCatLeftHomologyData.π.hom z) at h1
      rw [← h1]
      have h2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φn)
        ((A.sc n).moduleCatCyclesIso.inv.hom z)
      change (HomologicalComplex.homologyMap u n).hom ((A.sc n).homologyπ.hom _) =
        (B.sc n).homologyπ.hom ((ShortComplex.cyclesMap φn).hom _) at h2
      rw [h2]
      have h3 := ConcreteCategory.congr_hom (B.sc n).π_moduleCatCyclesIso_hom
        ((ShortComplex.cyclesMap φn).hom ((A.sc n).moduleCatCyclesIso.inv.hom z))
      change (B.sc n).moduleCatHomologyIso.hom.hom ((B.sc n).homologyπ.hom _) =
        (B.sc n).moduleCatLeftHomologyData.π.hom ((B.sc n).moduleCatCyclesIso.hom.hom _) at h3
      rw [h3, hcycEq]
    constructor
    · -- Injectivity: lift any cycle `zInf` in `QInf j` to a finite stage `m ≥ 1` and kill it at `m + 1`.
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨zInf, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hzInf_cyc : ((QInf.obj j).d n (n - 1)).hom zInf.1 = 0 := by
        have h := zInf.2
        change ((QInf.obj j).d n ((ComplexShape.down ℤ).next n)).hom zInf.1 = 0 at h
        rwa [hnext] at h
      have hColimDjSmall : IsColimit
          ((((evaluation J _).obj j).mapCocone (colimit.cocone (cellTower F))).whisker
            AsSmall.down.{0, 0, u}) :=
        (isColimitOfPreserves ((evaluation J _).obj j)
          (colimit.isColimit (cellTower F))).whiskerEquivalence AsSmall.equiv.{0, 0, u}.symm
      have : CategoryTheory.IsFiltered (AsSmall.{u} ℕ) :=
        CategoryTheory.IsFiltered.of_equivalence AsSmall.equiv.{0, 0, u}
      have hColimEval (r : ℤ) : IsColimit
          (((HomologicalComplex.eval (ModuleCat.{u} k) (.down ℤ) r) ⋙ forget (ModuleCat.{u} k)).mapCocone
            ((((evaluation J _).obj j).mapCocone (colimit.cocone (cellTower F))).whisker
              AsSmall.down.{0, 0, u})) :=
        isColimitOfPreserves (forget (ModuleCat.{u} k))
          (isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) (.down ℤ) r) hColimDjSmall)
      obtain ⟨m0S, w0Raw, hw0⟩ := Types.jointly_surjective_of_isColimit (hColimEval n) zInf.1
      let m0 : ℕ := AsSmall.down.obj m0S
      let w0 : ((cellStage F m0).1.obj j).X n := w0Raw
      have hw0' : (((colimit.ι (cellTower F) m0).app j).f n).hom w0 = zInf.1 := hw0
      -- `d(w0)` maps to `0` in `QInf.obj j`, so it vanishes at some stage `m1 ≥ m0`.
      have hdw0 : (((colimit.ι (cellTower F) m0).app j).f (n - 1)).hom
          ((((cellStage F m0).1.obj j).d n (n - 1)).hom w0) =
          (((colimit.ι (cellTower F) m0).app j).f (n - 1)).hom (0 : ((cellStage F m0).1.obj j).X (n - 1)) := by
        rw [map_zero]
        have hcomm := ConcreteCategory.congr_hom (((colimit.ι (cellTower F) m0).app j).comm n (n - 1)) w0
        change ((QInf.obj j).d n (n - 1)).hom ((((colimit.ι (cellTower F) m0).app j).f n).hom w0) =
          (((colimit.ι (cellTower F) m0).app j).f (n - 1)).hom
            ((((cellStage F m0).1.obj j).d n (n - 1)).hom w0) at hcomm
        rw [← hcomm, hw0', hzInf_cyc]
      obtain ⟨m1S, f01, g01, hf01⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff _ (hColimEval (n - 1))).1 hdw0
      let m1 : ℕ := AsSmall.down.obj m1S
      have hle01 : m0 ≤ m1 := leOfHom (AsSmall.down.map f01)
      let m : ℕ := m1 + 1
      have hle0m : m0 ≤ m := le_trans hle01 (Nat.le_succ m1)
      let zm : ((cellStage F m).1.obj j).X n :=
        ((((cellTower F).map (homOfLE hle0m)).app j).f n).hom w0
      have hzm_img : (((colimit.ι (cellTower F) m).app j).f n).hom zm = zInf.1 := by
        dsimp only [zm]
        have hw : ((cellTower F).map (homOfLE hle0m)).app j ≫ (colimit.ι (cellTower F) m).app j =
            (colimit.ι (cellTower F) m0).app j :=
          NatTrans.congr_app (colimit.w (cellTower F) (homOfLE hle0m)) j
        have hfn := ConcreteCategory.congr_hom
          (congrArg (fun u : (cellStage F m0).1.obj j ⟶ QInf.obj j ↦ u.f n) hw) w0
        exact hfn.trans hw0'
      have hzm_cyc : (((cellStage F m).1.obj j).d n (n - 1)).hom zm = 0 := by
        have hfac : homOfLE hle0m = homOfLE hle01 ≫ homOfLE (Nat.le_succ m1) := rfl
        have hcomm := ConcreteCategory.congr_hom
          ((((cellTower F).map (homOfLE hle0m)).app j).comm n (n - 1)) w0
        change (((cellStage F m).1.obj j).d n (n - 1)).hom zm =
          ((((cellTower F).map (homOfLE hle0m)).app j).f (n - 1)).hom
            ((((cellStage F m0).1.obj j).d n (n - 1)).hom w0) at hcomm
        rw [hcomm, hfac, (cellTower F).map_comp]
        change ((((cellTower F).map (homOfLE (Nat.le_succ m1))).app j).f (n - 1)).hom
          (((((cellTower F).map (homOfLE hle01)).app j).f (n - 1)).hom
            ((((cellStage F m0).1.obj j).d n (n - 1)).hom w0)) = 0
        have hf01' : ((((cellTower F).map (homOfLE hle01)).app j).f (n - 1)).hom
            ((((cellStage F m0).1.obj j).d n (n - 1)).hom w0) = 0 := by
          have hg0 : ((((cellTower F).map (AsSmall.down.map g01)).app j).f (n - 1)).hom
              (0 : ((cellStage F m0).1.obj j).X (n - 1)) = 0 := map_zero _
          exact hf01.trans hg0
        rw [hf01', map_zero]
      -- `p_m(zm) = pInf(zInf)` maps to `0` in `H_n(F.obj j)`, hence is a boundary `d_F(b)`.
      let fzInf : LinearMap.ker (((F.obj j).sc n).g.hom) :=
        ⟨((pInf.app j).f n).hom zInf.1, by
          change ((F.obj j).d n ((ComplexShape.down ℤ).next n)).hom _ = 0
          rw [hnext]
          have hcomm := ConcreteCategory.congr_hom ((pInf.app j).comm n (n - 1)) zInf.1
          change ((F.obj j).d n (n - 1)).hom (((pInf.app j).f n).hom zInf.1) =
            ((pInf.app j).f (n - 1)).hom (((QInf.obj j).d n (n - 1)).hom zInf.1) at hcomm
          rw [hcomm, hzInf_cyc, map_zero]⟩
      have hfz0 : ((F.obj j).sc n).moduleCatLeftHomologyData.π.hom fzInf = 0 :=
        (hpiNat (pInf.app j) zInf fzInf rfl).symm.trans hx
      rw [moduleCatLeftHomologyData_π_eq_zero_iff] at hfz0
      obtain ⟨b0, hb0⟩ := hfz0
      let b : (F.obj j).X (n + 1) := (eqToHom (congrArg (F.obj j).X hprev)).hom b0
      have hb : ((F.obj j).d (n + 1) n).hom b = (((cellStage F m).2.app j).f n).hom zm := by
        have hval := ConcreteCategory.congr_hom (eqToHom_comp_d (F.obj j) (c := n) hprev) b0
        change ((F.obj j).d (n + 1) n).hom b = _ at hval
        have hcomp : (colimit.ι (cellTower F) m).app j ≫ pInf.app j = (cellStage F m).2.app j :=
          NatTrans.congr_app (colimit.ι_desc (cellTowerCocone F) m) j
        have hfn := ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f n) hcomp) zm
        change ((pInf.app j).f n).hom ((((colimit.ι (cellTower F) m).app j).f n).hom zm) =
          (((cellStage F m).2.app j).f n).hom zm at hfn
        rw [hzm_img] at hfn
        exact (hval.trans hb0).trans hfn
      let β : CellIdxB (cellStage F (m1 + 1)).2 := ⟨j, n, zm, hzm_cyc, b, hb⟩
      -- The disk attached for `β` at stage `m1 + 2` bounds `cellStageTransition(zm)`, hence bounds `zInf` in `QInf`.
      let ιD : diskComplex k n ⟶ (cellStage F (m1 + 2)).1.obj j :=
        Limits.Sigma.ι (fun _ : j ⟶ j ↦ diskComplex k n) (𝟙 j) ≫
          (Limits.Sigma.ι (fun β' : CellIdxB (cellStage F (m1 + 1)).2 ↦
            freeObj β'.j (diskComplex k β'.n)) β).app j ≫
          (pushout.inr (cellStepLeft (cellStage F (m1 + 1)).2)
            (cellStepRight (cellStage F (m1 + 1)).2)).app j
      let oneD : (diskComplex k n).X (n + 1) :=
        (eqToHom (by dsimp only [diskComplex]; simp) :
          ModuleCat.of k k ⟶ (diskComplex k n).X (n + 1)).hom (1 : k)
      have hd_stage : (((cellStage F (m1 + 2)).1.obj j).d (n + 1) n).hom ((ιD.f (n + 1)).hom oneD) =
          (((cellStageTransition F (m1 + 1)).app j).f n).hom zm :=
        cellStage_disk_boundary (cellStage F (m1 + 1)).2 β
      change ((QInf.obj j).sc n).moduleCatLeftHomologyData.π.hom zInf = 0
      rw [moduleCatLeftHomologyData_π_eq_zero_iff]
      let yInf : (QInf.obj j).X (n + 1) :=
        (((colimit.ι (cellTower F) (m1 + 2)).app j).f (n + 1)).hom ((ιD.f (n + 1)).hom oneD)
      refine ⟨(eqToHom (congrArg (QInf.obj j).X hprev.symm)).hom yInf, ?_⟩
      have hdval := ConcreteCategory.congr_hom
        (eqToHom_comp_d (QInf.obj j) (c := n) hprev.symm) yInf
      change (((QInf.obj j).sc n).f).hom
          ((eqToHom (congrArg (QInf.obj j).X hprev.symm)).hom yInf) =
        ((QInf.obj j).d (n + 1) n).hom yInf at hdval
      rw [hdval]
      have hcommInf := ConcreteCategory.congr_hom
        (((colimit.ι (cellTower F) (m1 + 2)).app j).comm (n + 1) n) ((ιD.f (n + 1)).hom oneD)
      change ((QInf.obj j).d (n + 1) n).hom yInf =
        (((colimit.ι (cellTower F) (m1 + 2)).app j).f n).hom
          ((((cellStage F (m1 + 2)).1.obj j).d (n + 1) n).hom ((ιD.f (n + 1)).hom oneD)) at hcommInf
      rw [hcommInf, hd_stage]
      have hw : (cellStageTransition F (m1 + 1)).app j ≫ (colimit.ι (cellTower F) (m1 + 2)).app j =
          (colimit.ι (cellTower F) (m1 + 1)).app j := by
        have h1 := NatTrans.congr_app (colimit.w (cellTower F) (homOfLE (Nat.le_succ (m1 + 1)))) j
        change (cellTowerMap F (Nat.le_succ (m1 + 1))).app j ≫
            (colimit.ι (cellTower F) (m1 + 2)).app j = _ at h1
        rw [cellTowerMap_succ] at h1
        exact h1
      have hfn := ConcreteCategory.congr_hom
        (congrArg (fun u : (cellStage F (m1 + 1)).1.obj j ⟶ QInf.obj j ↦ u.f n) hw) zm
      exact hfn.trans hzm_img
    · intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hz_cyc : ((F.obj j).d n (n - 1)).hom z.1 = 0 := by
        have h := z.2
        change ((F.obj j).d n ((ComplexShape.down ℤ).next n)).hom z.1 = 0 at h
        rwa [hnext] at h
      let α : CellIdxA F := ⟨j, n, z.1, hz_cyc⟩
      let ιS : sphereComplex k n ⟶ QInf.obj j :=
        Limits.Sigma.ι (fun _ : j ⟶ j ↦ sphereComplex k n) (𝟙 j) ≫
          (Limits.Sigma.ι (fun α' : CellIdxA F ↦ freeObj α'.j (sphereComplex k α'.n)) α).app j ≫
          (colimit.ι (cellTower F) 1).app j
      have hιSp : ιS ≫ pInf.app j = sphereMapOfCycle n z.1 hz_cyc := by
        have h1 : (colimit.ι (cellTower F) 1).app j ≫ pInf.app j = (cellStage F 1).2.app j :=
          NatTrans.congr_app (colimit.ι_desc (cellTowerCocone F) 1) j
        have h2 : (Limits.Sigma.ι (fun α' : CellIdxA F ↦ freeObj α'.j (sphereComplex k α'.n)) α).app j ≫
            (cellStage F 1).2.app j = (freeObjDesc j (sphereMapOfCycle n z.1 hz_cyc)).app j :=
          NatTrans.congr_app (Limits.Sigma.ι_comp_desc _ α) j
        have h12 : ((Limits.Sigma.ι (fun α' : CellIdxA F ↦ freeObj α'.j (sphereComplex k α'.n)) α).app j ≫
            (colimit.ι (cellTower F) 1).app j) ≫ pInf.app j =
            (freeObjDesc j (sphereMapOfCycle n z.1 hz_cyc)).app j :=
          (Category.assoc _ _ _).trans
            ((congrArg ((Limits.Sigma.ι (fun α' : CellIdxA F ↦ freeObj α'.j (sphereComplex k α'.n)) α).app j ≫ ·) h1).trans h2)
        have h3 : Limits.Sigma.ι (fun _ : j ⟶ j ↦ sphereComplex k n) (𝟙 j) ≫
            (freeObjDesc j (sphereMapOfCycle n z.1 hz_cyc)).app j =
            sphereMapOfCycle n z.1 hz_cyc := by
          dsimp only [freeObjDesc]
          rw [Limits.Sigma.ι_comp_desc, CategoryTheory.Functor.map_id, Category.comp_id]
        exact (Category.assoc _ _ _).trans
          ((congrArg (Limits.Sigma.ι (fun _ : j ⟶ j ↦ sphereComplex k n) (𝟙 j) ≫ ·) h12).trans h3)
      let oneS : (sphereComplex k n).X n :=
        (eqToHom (by dsimp only [sphereComplex]; simp) :
          ModuleCat.of k k ⟶ (sphereComplex k n).X n).hom (1 : k)
      let qz : LinearMap.ker (((QInf.obj j).sc n).g.hom) :=
        ⟨(ιS.f n).hom oneS, by
          change ((QInf.obj j).d n ((ComplexShape.down ℤ).next n)).hom ((ιS.f n).hom oneS) = 0
          rw [hnext]
          have hcomm := ConcreteCategory.congr_hom (ιS.comm n (n - 1)) oneS
          change ((QInf.obj j).d n (n - 1)).hom ((ιS.f n).hom oneS) =
            (ιS.f (n - 1)).hom (((sphereComplex k n).d n (n - 1)).hom oneS) at hcomm
          have hdS : (sphereComplex k n).d n (n - 1) = 0 := rfl
          rw [hcomm, hdS]; simp⟩
      refine ⟨((QInf.obj j).sc n).moduleCatLeftHomologyData.π.hom qz, ?_⟩
      apply hpiNat (pInf.app j) qz z
      have hval := ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f n) hιSp) oneS
      change ((pInf.app j).f n).hom ((ιS.f n).hom oneS) =
        ((sphereMapOfCycle n z.1 hz_cyc).f n).hom oneS at hval
      have honeS : ((sphereMapOfCycle n z.1 hz_cyc).f n).hom oneS = z.1 := by
        dsimp only [sphereMapOfCycle, oneS]
        simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
        let e1 : ModuleCat.of k k ⟶ (sphereComplex k n).X n :=
          eqToHom (by dsimp only [sphereComplex]; simp)
        let e2 : (sphereComplex k n).X n ⟶ ModuleCat.of k k :=
          eqToHom (by dsimp only [sphereComplex]; simp)
        have htr : e1 ≫ e2 = 𝟙 (ModuleCat.of k k) := by dsimp only [e1, e2]; simp
        change ((e1 ≫ e2).hom (1 : k)) • z.1 = z.1
        rw [htr]; exact one_smul k z.1
      exact (hval.trans honeS).symm
  exact (ConcreteCategory.isIso_iff_bijective _).2 hbij

private theorem isInjectivelyFibrant_cellTower_mapping {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] (F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
    (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    letI := kanQuillenModelCategory.{u}
    IsInjectivelyFibrant ((colimit (cellTower F)).op ⋙ mappingSimplicialSetContraFunctor W) := by
  let := kanQuillenModelCategory.{u}
  let M := mappingSimplicialSetContraFunctor W
  let QInf : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ := colimit (cellTower F)
  let Rdiag : ℕᵒᵖ ⥤ (Jᵒᵖ ⥤ SSet.{u}) :=
    { obj := fun m ↦ ((cellTower F).obj m.unop).op ⋙ M
      map := fun f ↦ Functor.whiskerRight (NatTrans.op ((cellTower F).map f.unop)) M
      map_id := fun m ↦ by
        ext i : 2; dsimp only [Functor.whiskerRight_app, NatTrans.op_app]
        change M.map ((cellTowerMap F (le_refl m.unop)).app i.unop).op = _
        rw [cellTowerMap_refl]; simp
      map_comp := fun f g ↦ by
        ext i : 2; dsimp only [Functor.whiskerRight_app, NatTrans.op_app]
        change M.map ((cellTowerMap F (le_trans (leOfHom g.unop) (leOfHom f.unop))).app i.unop).op = _
        rw [cellTowerMap_comp F (leOfHom g.unop) (leOfHom f.unop)]; simp }
  let tR : Cone Rdiag :=
    { pt := QInf.op ⋙ M
      π :=
        { app := fun m ↦ Functor.whiskerRight (NatTrans.op (colimit.ι (cellTower F) m.unop)) M
          naturality := fun m₁ m₂ f ↦ by
            ext i : 2
            dsimp only [Rdiag, Functor.const_obj_obj, Functor.const_obj_map,
              Functor.whiskerRight_app, NatTrans.op_app]
            rw [Category.id_comp]
            change M.map ((colimit.ι (cellTower F) m₂.unop).app i.unop).op =
              M.map ((colimit.ι (cellTower F) m₁.unop).app i.unop).op ≫
                M.map (((cellTower F).map f.unop).app i.unop).op
            rw [← M.map_comp, ← op_comp]
            congr 2
            exact (NatTrans.congr_app (colimit.w (cellTower F) f.unop) i.unop).symm } }
  have htR : IsLimit tR := by
    have : HasColimitsOfSize.{0, 0} (ModuleCat.{u} k) := hasColimitsOfSizeShrink.{0, 0, u, u} _
    have : PreservesLimitsOfShape ℕᵒᵖ (forget AddCommGrpCat.{u}) :=
      preservesLimitsOfShape_of_equiv AsSmall.equiv.{0, 0, u}.op.symm (forget AddCommGrpCat.{u})
    have hpt (i : Jᵒᵖ) : IsLimit (((evaluation Jᵒᵖ SSet.{u}).obj i).mapCone tR) := by
      have hColim_i : IsColimit (((evaluation J _).obj i.unop).mapCocone
          (colimit.cocone (cellTower F))) :=
        isColimitOfPreserves ((evaluation J _).obj i.unop) (colimit.isColimit (cellTower F))
      let hLim_i := isLimit_mappingSimplicialSet_of_isColimit hColim_i W
      let toC (s : Cone (Rdiag ⋙ (evaluation Jᵒᵖ SSet.{u}).obj i)) :
          Cone ((cellTower F ⋙ (evaluation J _).obj i.unop).op ⋙ M) :=
        { pt := s.pt
          π :=
            { app := fun m ↦ s.π.app m
              naturality := fun m₁ m₂ α ↦ s.π.naturality α } }
      exact
        { lift := fun s ↦ hLim_i.lift (toC s)
          fac := fun s m ↦ hLim_i.fac (toC s) m
          uniq := fun s f hf ↦ hLim_i.uniq (toC s) f hf }
    exact evaluationJointlyReflectsLimits _ (fun i ↦ hpt i)
  have hR0 : IsTerminal (Rdiag.obj (op 0)) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ { app := fun i ↦ (isTerminal_mappingSimplicialSet_zero W).from (X.obj i)
                 naturality := fun _ _ _ ↦ (isTerminal_mappingSimplicialSet_zero W).hom_ext _ _ })
      (fun X f ↦ by ext i : 2; exact (isTerminal_mappingSimplicialSet_zero W).hom_ext _ _)
  exact isInjectivelyFibrant_of_natInvLimit Rdiag hR0
    (fun m ↦ by
      change injectiveFibrations Jᵒᵖ SSet.{u}
        (Functor.whiskerRight (NatTrans.op (cellTowerMap F (Nat.le_succ m))) M)
      rw [cellTowerMap_succ]
      exact injectiveFibrations_cellTower_step F W m)
    htR

/-- For any filtered small category `J`, any diagram `F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ`,
any cocone `c : Cocone F` whose comparison `colimit.desc F c` is a quasi-isomorphism, and any
target complex `W`, the contravariant mapping-space cone `mappingSimplicialSet (-, W) (c.op)` is a
homotopy limit in `SSet.{u}` (with the Kan–Quillen model structure). -/
theorem isHomotopyLimit_mappingSimplicialSet_of_filtered_quasiIso {k : Type u} [Field k]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Cocone F)
    (hc : QuasiIso (colimit.desc F c)) (W : ChainComplex (ModuleCat.{u} k) ℤ) :
    letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
    letI := kanQuillenModelCategory.{u}
    IsHomotopyLimit (((eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj W).mapCone c.op) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let := kanQuillenModelCategory.{u}
  rw [mappingSimplicialSetContraFunctor_eq W]
  let M := mappingSimplicialSetContraFunctor W
  let QInf : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ := colimit (cellTower F)
  let pInf : QInf ⟶ F := colimit.desc (cellTower F) (cellTowerCocone F)
  have hQFib : IsInjectivelyFibrant (QInf.op ⋙ M) :=
    isInjectivelyFibrant_cellTower_mapping F W
  have hRwe : diagramWeakEquivalences Jᵒᵖ SSet.{u} (Functor.whiskerRight (NatTrans.op pInf) M) := by
    rw [diagramWeakEquivalences_iff]
    intro j
    exact weakEquivalence_mappingSimplicialSetPrecomp_of_quasiIso (pInf.app j.unop)
      (quasiIso_cellTower_desc_app F j.unop) W
  let R : InjectiveFibrantReplacement (F.op ⋙ M) :=
    ⟨QInf.op ⋙ M, Functor.whiskerRight (NatTrans.op pInf) M, hRwe, hQFib⟩
  let tLim : Cone R.diagram := M.mapCone (colimit.cocone QInf).op
  have htLim : IsLimit tLim :=
    isLimit_mappingSimplicialSet_of_isColimit (colimit.isColimit QInf) W
  rw [isHomotopyLimit_kanQuillen_iff _ R htLim]
  have hLiftEq : htLim.lift ((Cone.postcompose R.hom).obj (M.mapCone c.op)) =
      mappingSimplicialSetPrecomp (colimMap pInf ≫ colimit.desc F c) W := by
    apply htLim.hom_ext
    intro j
    rw [htLim.fac]
    dsimp only [Cone.postcompose, R, tLim, M, mappingSimplicialSetContraFunctor,
      Functor.mapCone_π_app, Functor.whiskerRight_app, NatTrans.op_app]
    have hL : mappingSimplicialSetPrecomp (c.ι.app j.unop) W ≫
        mappingSimplicialSetPrecomp (pInf.app j.unop) W =
      mappingSimplicialSetPrecomp (pInf.app j.unop ≫ c.ι.app j.unop) W := by
      dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
      rw [← Functor.whiskerRight_comp, mappingSimplicialPrecomp_comp]
    have hR : mappingSimplicialSetPrecomp (colimMap pInf ≫ colimit.desc F c) W ≫
        mappingSimplicialSetPrecomp (colimit.ι QInf j.unop) W =
      mappingSimplicialSetPrecomp (colimit.ι QInf j.unop ≫ colimMap pInf ≫ colimit.desc F c) W := by
      dsimp only [mappingSimplicialSetPrecomp, mappingSimplicialSet]
      rw [← Functor.whiskerRight_comp, ← mappingSimplicialPrecomp_comp]
    change mappingSimplicialSetPrecomp (c.ι.app j.unop) W ≫
        mappingSimplicialSetPrecomp (pInf.app j.unop) W =
      mappingSimplicialSetPrecomp (colimMap pInf ≫ colimit.desc F c) W ≫
        mappingSimplicialSetPrecomp (colimit.ι QInf j.unop) W
    rw [hL, hR]
    congr 1
    rw [ι_colimMap_assoc, colimit.ι_desc]
  rw [hLiftEq]
  have hqMap : QuasiIso (colimMap pInf) :=
    quasiIso_colimMap_of_hasExactColimitsOfShape pInf (quasiIso_cellTower_desc_app F)
  have hqComp : QuasiIso (colimMap pInf ≫ colimit.desc F c) := quasiIso_comp _ _
  exact (weakEquivalence_iff _).1
    (weakEquivalence_mappingSimplicialSetPrecomp_of_quasiIso _ hqComp W)

/-! #### Part 5.4: Small-full recognition of colimit and limit diagrams in `ModCat k` -/

section ModCatRecognition

variable {k : Type u} [Field k]

local instance (k : Type u) [Field k] : SimplicialCategory (ChainComplex (ModuleCat.{u} k) ℤ) :=
  chainComplexSimplicialCategory (ModuleCat.{u} k)

private abbrev modCatOrdinary (k : Type u) [Field k] :
    ChainComplex (ModuleCat.{u} k) ℤ ⥤
      ForgetEnrichment SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) :=
  ForgetEnrichment.equivInverse SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)

private abbrev liftedModCatOrdinary (k : Type u) [Field k] :
    ChainComplex (ModuleCat.{u} k) ℤ ⥤
      ForgetEnrichment SSet.{u + 1}
        (TransportEnrichment (SSet.uliftFunctor.{u + 1, u}) (ChainComplex (ModuleCat.{u} k) ℤ)) :=
  modCatOrdinary k ⋙
    (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).functor

/-- Coherent nerve of an ordinary `I`-diagram `F : I ⥤ ChainComplex (ModuleCat.{u} k) ℤ`
in `ModCat k`. -/
def modCatDiagramNerve {I : Type u} [SmallCategory I]
    (F : I ⥤ ChainComplex (ModuleCat.{u} k) ℤ) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) ⟶ ModCat k :=
  liftedStrictDiagramNerve (F ⋙ liftedModCatOrdinary k) ≫
    (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom

/-- Coherent nerve of an ordinary cocone `c : Cocone F` in `ModCat k`. -/
def modCatCoconeNerve {I : Type u} [SmallCategory I]
    {F : I ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Cocone F) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶ ModCat k :=
  strictCoconeNerve ((liftedModCatOrdinary k).mapCocone c) ≫
    (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom

/-- Coherent nerve of an ordinary cone `c : Cone F` in `ModCat k`. -/
def modCatConeNerve {I : Type u} [SmallCategory I]
    {F : I ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Cone F) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶ ModCat k :=
  strictConeNerve ((liftedModCatOrdinary k).mapCone c) ≫
    (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem modCatCoconeNerve_base {I : Type u} [SmallCategory I]
    {F : I ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Cocone F) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ≫
        modCatCoconeNerve c = modCatDiagramNerve F := by
  dsimp only [modCatCoconeNerve, modCatDiagramNerve]
  rw [← Category.assoc, strictCoconeNerve_base]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem modCatConeNerve_base {I : Type u} [SmallCategory I]
    {F : I ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Cone F) :
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ≫
        modCatConeNerve c = modCatDiagramNerve F := by
  dsimp only [modCatConeNerve, modCatDiagramNerve]
  rw [← Category.assoc, strictConeNerve_base]

private def modCatVertexObject (x : (ModCat k) _⦋0⦌) :
    ForgetEnrichment SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) :=
  simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ) x

private theorem modCatVertexObject_injective :
    Function.Injective (modCatVertexObject (k := k)) :=
  (simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)).injective

private abbrev modCatSmallFullObject (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T]
    (x : Shrink.{u} T) :
    ForgetEnrichment SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) :=
  modCatVertexObject ((equivShrink T).symm x).1

private theorem modCatSmallFullObject_injective (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    Function.Injective (modCatSmallFullObject T) :=
  fun _ _ h ↦ (equivShrink T).symm.injective (Subtype.ext (modCatVertexObject_injective h))

private abbrev ModCatSmallFull (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] : Type u :=
  ForgetEnrichment SSet.{u} (InducedSimplicialCategory (modCatSmallFullObject T))

private abbrev modCatSmallFullInclusion (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    EnrichedFunctor SSet.{u} (ModCatSmallFull T)
      (ForgetEnrichment SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)) :=
  inducedSimplicialInclusion (modCatSmallFullObject T)

private def modCatSmallFullNerveMap (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    (SSet.uliftFunctor.{u + 1, u}).obj (SimplicialNerve (ModCatSmallFull T)) ⟶ ModCat k :=
  uliftSimplicialNerveMap (modCatSmallFullInclusion T)

private theorem mono_modCatSmallFullNerveMap (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    Mono (modCatSmallFullNerveMap T) :=
  mono_uliftSimplicialNerveMap (modCatSmallFullInclusion T)
    (modCatSmallFullObject_injective T) (isIso_inducedSimplicialInclusion_map _)

private theorem isFullOnVertices_modCatSmallFullNerveMap (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    IsFullOnVertices (modCatSmallFullNerveMap T) :=
  isFullOnVertices_uliftSimplicialNerveMap (modCatSmallFullInclusion T)
    (modCatSmallFullObject_injective T) (isIso_inducedSimplicialInclusion_map _)

private theorem range_modCatSmallFullNerveMap_zero (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    Set.range ((modCatSmallFullNerveMap T).app (op ⦋0⦌)) = T := by
  have key := mem_range_uliftSimplicialNerveMap_zero (modCatSmallFullInclusion T)
    (modCatSmallFullObject_injective T) (isIso_inducedSimplicialInclusion_map _)
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (key x).1 hx
    have hz' : modCatVertexObject ((equivShrink T).symm z).1 = modCatVertexObject x := hz
    rw [← modCatVertexObject_injective hz']
    exact ((equivShrink T).symm z).2
  · intro hxT
    apply (key x).2
    refine ⟨equivShrink T ⟨x, hxT⟩, ?_⟩
    change modCatVertexObject ((equivShrink T).symm (equivShrink T ⟨x, hxT⟩)).1 = _
    rw [Equiv.symm_apply_apply]
    rfl

private def modCatSmallFullNerveIso (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    (SSet.uliftFunctor.{u + 1, u}).obj (SimplicialNerve (ModCatSmallFull T)) ≅
      (fullSubcategory (ModCat k) (vertexObjectProperty T) : SSet.{u + 1}) :=
  letI := mono_modCatSmallFullNerveMap T
  fullOnVerticesIso _ (isFullOnVertices_modCatSmallFullNerveMap T) ≪≫
    Subcomplex.eqToIso (by
      change fullSubcategory _ (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈
        Set.range ((modCatSmallFullNerveMap T).app (op ⦋0⦌))) = _
      rw [range_modCatSmallFullNerveMap_zero])

@[reassoc (attr := simp)]
private theorem modCatSmallFullNerveIso_hom_ι (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    (modCatSmallFullNerveIso T).hom ≫
      (fullSubcategory (ModCat k) (vertexObjectProperty T)).ι = modCatSmallFullNerveMap T :=
  rfl

private abbrev modCatSmallFullInclFunctor (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :=
  underlyingFunctor (modCatSmallFullInclusion T)

private theorem modCatSmallFullInclFunctor_map {T : Set ((ModCat k) _⦋0⦌)} [Small.{u} T]
    {X Y : ModCatSmallFull T} (f : X ⟶ Y) :
    (modCatSmallFullInclFunctor T).map f =
      (show (modCatSmallFullInclFunctor T).obj X ⟶ (modCatSmallFullInclFunctor T).obj Y from f) := by
  apply (eHomEquiv SSet.{u}).injective
  refine (eHomEquiv_underlyingFunctor_map (modCatSmallFullInclusion T) f).trans ?_
  exact Category.comp_id _

private def modCatSmallFullInclFF (T : Set ((ModCat k) _⦋0⦌)) [Small.{u} T] :
    (modCatSmallFullInclFunctor T).FullyFaithful where
  preimage f := f
  map_preimage f := modCatSmallFullInclFunctor_map (T := T) f
  preimage_map f := modCatSmallFullInclFunctor_map (T := T) f

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem modCat_liftedStrictDiagramNerve_comp {I : Type u} [SmallCategory I]
    {C : Type u} [Category.{u} C] [SimplicialCategory C]
    (E : EnrichedFunctor SSet.{u} C (ForgetEnrichment SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)))
    (F : I ⥤ C) :
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap F ≫ ordinaryToSimplicialNerve C) ≫
      uliftSimplicialNerveMap E =
    liftedStrictDiagramNerve (F ⋙ underlyingFunctor E ⋙
      (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).functor) ≫
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  apply (enrichedFunctorTransportEquiv (SSet.uliftFunctor.{u + 1, u}) fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u})
      ((ordinaryChainSimplex (σ.down ⋙ F)).comp SSet.{u} E) =
    enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u})
      (nerveSimplexEquiv (ChainComplex (ModuleCat.{u} k) ℤ) d
        (ordinaryChainSimplex (σ.down ⋙ F ⋙ underlyingFunctor E ⋙
          (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).functor)))
  rw [ordinaryChainSimplex_comp, nerveSimplexEquiv_transport]
  exact OriginalOrdinaryStrictModelComparison.transport_chain (F ⋙ underlyingFunctor E) σ.down

private def modCatRightConeExt {I : Type u} [SmallCategory I]
    {D : Type (u + 1)} [Category.{u} D] {F : I ⥤ D} (c : Cocone F) :
    OrdinaryRightCone I ⥤ D :=
  Join.mkFunctor F ((Functor.const _).obj c.pt)
    { app := fun p ↦ c.ι.app p.1
      naturality := fun _ _ f ↦ c.ι.naturality f.1 }

private def modCatLeftConeExt {I : Type u} [SmallCategory I]
    {D : Type (u + 1)} [Category.{u} D] {F : I ⥤ D} (c : Cone F) :
    Join.{u, u, u, u} (ULift.{u} (Fin 1)) I ⥤ D :=
  Join.mkFunctor ((Functor.const _).obj c.pt) F
    { app := fun p ↦ c.π.app p.2
      naturality := fun _ _ f ↦ c.π.naturality f.2 }

private theorem modCatRightConeExt_mapCocone {I : Type u} [SmallCategory I]
    {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u + 1} D]
    [SimplicialCategory D] {F : I ⥤ C} (c : Cocone F) (G : C ⥤ D) :
    ordinaryRightConeExtension.{u, u + 1} (G.mapCocone c) = modCatRightConeExt c ⋙ G := by
  refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun i j f ↦ ?_
  induction f using Join.homInduction with
  | left i j f => change G.map (F.map f) = 𝟙 _ ≫ G.map (F.map f) ≫ 𝟙 _; simp
  | right i j f => change 𝟙 (G.obj c.pt) = 𝟙 _ ≫ G.map (𝟙 c.pt) ≫ 𝟙 _; simp
  | edge i j => change G.map (c.ι.app i) = 𝟙 _ ≫ G.map (c.ι.app i) ≫ 𝟙 _; simp

private theorem modCatLeftConeExt_mapCone {I : Type u} [SmallCategory I]
    {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u + 1} D]
    [SimplicialCategory D] {F : I ⥤ C} (c : Cone F) (G : C ⥤ D) :
    ordinaryLeftConeExtension.{u, u + 1} (G.mapCone c) = modCatLeftConeExt c ⋙ G := by
  refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun i j f ↦ ?_
  induction f using Join.homInduction with
  | left i j f => change 𝟙 (G.obj c.pt) = 𝟙 _ ≫ G.map (𝟙 c.pt) ≫ 𝟙 _; simp
  | right i j f => change G.map (F.map f) = 𝟙 _ ≫ G.map (F.map f) ≫ 𝟙 _; simp
  | edge i j => change G.map (c.π.app j) = 𝟙 _ ≫ G.map (c.π.app j) ≫ 𝟙 _; simp

private theorem modCatRightConeExt_mapCocone_u {I : Type u} [SmallCategory I]
    {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
    {F : I ⥤ C} (c : Cocone F) (G : C ⥤ D) :
    modCatRightConeExt (G.mapCocone c) = modCatRightConeExt c ⋙ G := by
  refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun i j f ↦ ?_
  induction f using Join.homInduction with
  | left i j f => change G.map (F.map f) = 𝟙 _ ≫ G.map (F.map f) ≫ 𝟙 _; simp
  | right i j f => change 𝟙 (G.obj c.pt) = 𝟙 _ ≫ G.map (𝟙 c.pt) ≫ 𝟙 _; simp
  | edge i j => change G.map (c.ι.app i) = 𝟙 _ ≫ G.map (c.ι.app i) ≫ 𝟙 _; simp

private theorem modCatLeftConeExt_mapCone_u {I : Type u} [SmallCategory I]
    {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
    {F : I ⥤ C} (c : Cone F) (G : C ⥤ D) :
    modCatLeftConeExt (G.mapCone c) = modCatLeftConeExt c ⋙ G := by
  refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun i j f ↦ ?_
  induction f using Join.homInduction with
  | left i j f => change 𝟙 (G.obj c.pt) = 𝟙 _ ≫ G.map (𝟙 c.pt) ≫ 𝟙 _; simp
  | right i j f => change G.map (F.map f) = 𝟙 _ ≫ G.map (F.map f) ≫ 𝟙 _; simp
  | edge i j => change G.map (c.π.app j) = 𝟙 _ ≫ G.map (c.π.app j) ≫ 𝟙 _; simp

private def modCatLiftDiagram {I C : Type u} [SmallCategory I] [SmallCategory C]
    {D : Type (u + 1)} [Category.{u} D] {U : C ⥤ D} (hU : U.FullyFaithful)
    {F : I ⥤ D} (x : I → C) (hx : ∀ i, U.obj (x i) = F.obj i) : I ⥤ C where
  obj := x
  map {i j} f := hU.preimage (eqToHom (hx i) ≫ F.map f ≫ eqToHom (hx j).symm)
  map_id i := hU.map_injective (by simp)
  map_comp f g := hU.map_injective (by simp)

private def modCatLiftCocone {I C : Type u} [SmallCategory I] [SmallCategory C]
    {D : Type (u + 1)} [Category.{u} D] {U : C ⥤ D} (hU : U.FullyFaithful)
    {F : I ⥤ D} (c : Cocone F) (x : I → C) (hx : ∀ i, U.obj (x i) = F.obj i)
    (p : C) (hp : U.obj p = c.pt) : Cocone (modCatLiftDiagram hU x hx) where
  pt := p
  ι :=
    { app := fun i ↦ hU.preimage (eqToHom (hx i) ≫ c.ι.app i ≫ eqToHom hp.symm)
      naturality := fun i j f ↦ hU.map_injective (by simp [modCatLiftDiagram, Category.assoc]) }

private theorem modCatLiftCocone_extension {I C : Type u} [SmallCategory I] [SmallCategory C]
    {D : Type (u + 1)} [Category.{u} D] {U : C ⥤ D} (hU : U.FullyFaithful)
    {F : I ⥤ D} (c : Cocone F) (x : I → C) (hx : ∀ i, U.obj (x i) = F.obj i)
    (p : C) (hp : U.obj p = c.pt) :
    ordinaryRightConeExtension (modCatLiftCocone hU c x hx p hp) ⋙ U = modCatRightConeExt c := by
  let hobj : ∀ j, (ordinaryRightConeExtension (modCatLiftCocone hU c x hx p hp) ⋙ U).obj j =
      (modCatRightConeExt c).obj j := fun j ↦ match j with
    | .left i => hx i
    | .right _ => hp
  refine CategoryTheory.Functor.ext hobj fun j l f ↦ ?_
  induction f using Join.homInduction with
  | left i j f => exact hU.map_preimage _
  | right i j f => change U.map (𝟙 p) = eqToHom hp ≫ 𝟙 c.pt ≫ eqToHom hp.symm; simp
  | edge i j => exact hU.map_preimage _

private def modCatLiftCone {I C : Type u} [SmallCategory I] [SmallCategory C]
    {D : Type (u + 1)} [Category.{u} D] {U : C ⥤ D} (hU : U.FullyFaithful)
    {F : I ⥤ D} (c : Cone F) (x : I → C) (hx : ∀ i, U.obj (x i) = F.obj i)
    (p : C) (hp : U.obj p = c.pt) : Cone (modCatLiftDiagram hU x hx) where
  pt := p
  π :=
    { app := fun i ↦ hU.preimage (eqToHom hp ≫ c.π.app i ≫ eqToHom (hx i).symm)
      naturality := fun i j f ↦ hU.map_injective (by simp [modCatLiftDiagram, Category.assoc]) }

private theorem modCatLiftCone_extension {I C : Type u} [SmallCategory I] [SmallCategory C]
    {D : Type (u + 1)} [Category.{u} D] {U : C ⥤ D} (hU : U.FullyFaithful)
    {F : I ⥤ D} (c : Cone F) (x : I → C) (hx : ∀ i, U.obj (x i) = F.obj i)
    (p : C) (hp : U.obj p = c.pt) :
    ordinaryLeftConeExtension (modCatLiftCone hU c x hx p hp) ⋙ U = modCatLeftConeExt c := by
  let hobj : ∀ j, (ordinaryLeftConeExtension (modCatLiftCone hU c x hx p hp) ⋙ U).obj j =
      (modCatLeftConeExt c).obj j := fun j ↦ match j with
    | .left _ => hp
    | .right i => hx i
  refine CategoryTheory.Functor.ext hobj fun j l f ↦ ?_
  induction f using Join.homInduction with
  | left i j f => change U.map (𝟙 p) = eqToHom hp ≫ 𝟙 c.pt ≫ eqToHom hp.symm; simp
  | right i j f => exact hU.map_preimage _
  | edge i j => exact hU.map_preimage _

private def modCatLeftEdges (I : Type u) [SmallCategory I] :
    Cone (Join.inclRight (ULift.{u} (Fin 1)) I) where
  pt := Join.left (ULift.up 0)
  π :=
    { app := fun i ↦ Join.edge _ i
      naturality := fun _ j _ ↦
        Subsingleton.elim
          (α := (Join.left (ULift.up 0 : ULift.{u} (Fin 1)) ⟶ Join.right j : Type u)) _ _ }

private def modCatRightEdges (I : Type u) [SmallCategory I] :
    Cocone (Join.inclLeft I (ULift.{u} (Fin 1))) where
  pt := Join.right (ULift.up 0)
  ι :=
    { app := fun i ↦ Join.edge i _
      naturality := fun i _ _ ↦
        Subsingleton.elim
          (α := (Join.left i ⟶ Join.right (ULift.up 0 : ULift.{u} (Fin 1)) : Type u)) _ _ }

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_postcomp_iso_modCat {K X Y : SSet.{u + 1}} (e : X ≅ Y)
    (f : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ X) :
    IsColimitDiagram (f ≫ e.hom) ↔ IsColimitDiagram f := by
  rw [isColimitDiagram_iff_isLimitDiagram_opposite, isColimitDiagram_iff_isLimitDiagram_opposite,
    oppositeCoconeDiagram_postcomp]
  exact (isLimitDiagram_iff_postcomp_iso_aux _ (SSet.opFunctor.mapIso e)).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Colimit recognition in `ModCat k`** (via HTT Theorem 4.2.4.1 on small full subcategories):
a cocone `c : Cocone F` in `ChainComplex (ModuleCat.{u} k) ℤ` gives a colimit diagram in `ModCat k`
if and only if its contravariant mapping-space cone `Map(-, W)(c.op)` is a Kan–Quillen homotopy
limit in `SSet.{u}` for every chain complex `W`. -/
theorem isColimitDiagram_modCat_of_forall_isHomotopyLimit {I : Type u} [SmallCategory I]
    {F : I ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Cocone F)
    (hc : ∀ W : ChainComplex (ModuleCat.{u} k) ℤ,
      letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
      letI := kanQuillenModelCategory.{u}
      IsHomotopyLimit (((eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj W).mapCone c.op)) :
    IsColimitDiagram (modCatCoconeNerve c) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  apply isColimitDiagram_of_forall_finite_fullSubcategory
  intro S hS q' hq'
  let V := Set.range ((modCatCoconeNerve c).app (op ⦋0⦌))
  let := small_vertices_of_uliftIso (uliftRightConeIso.{u, u + 1} (nerve I))
  let : Small.{u} V := small_range _
  let : Finite S := hS
  let T : Set ((ModCat k) _⦋0⦌) := V ∪ S
  let : Small.{u} T := small_union V S
  have hT : V ⊆ T := Set.subset_union_left
  have hCoconeEq : modCatCoconeNerve c =
      (liftedRightConeIso I).inv ≫
        liftedStrictDiagramNerve (modCatRightConeExt c ⋙ liftedModCatOrdinary k) ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom := by
    unfold modCatCoconeNerve strictCoconeNerve
    rw [Category.assoc, modCatRightConeExt_mapCocone]
  have hVert : ∀ j : OrdinaryRightCone I,
      modCatVertexObject ((modCatCoconeNerve c).app (op ⦋0⦌)
        ((liftedRightConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j)))) =
      (modCatOrdinary k).obj ((modCatRightConeExt c).obj j) := fun j ↦ by
    rw [hCoconeEq]
    change simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)
      ((simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom.app (op ⦋0⦌)
        ((liftedStrictDiagramNerve (modCatRightConeExt c ⋙ liftedModCatOrdinary k)).app (op ⦋0⦌)
          ((liftedRightConeIso I).inv.app (op ⦋0⦌)
            ((liftedRightConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j)))))) = _
    rw [Iso.hom_inv_id_app_apply, simplicialNerveEnrichmentULiftIso_vertex,
      coherentNerveVertexEquiv_eval, liftedStrictDiagramNerve_vertex]
    rfl
  let objT (j : OrdinaryRightCone I) : ModCatSmallFull T :=
    equivShrink T ⟨(modCatCoconeNerve c).app (op ⦋0⦌)
      ((liftedRightConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j))), hT ⟨_, rfl⟩⟩
  have hobjT (j : OrdinaryRightCone I) :
      (modCatSmallFullInclFunctor T).obj (objT j) =
      (modCatOrdinary k).obj ((modCatRightConeExt c).obj j) := by
    change modCatVertexObject ((equivShrink T).symm (equivShrink T _)).1 = _
    rw [Equiv.symm_apply_apply]
    exact hVert j
  have hobjT_left (i : I) :
      (modCatSmallFullInclFunctor T).obj (objT (.left i)) = (F ⋙ modCatOrdinary k).obj i :=
    hobjT (.left i)
  let cT : Cocone (modCatLiftDiagram (F := F ⋙ modCatOrdinary k) (modCatSmallFullInclFF T)
      (fun i ↦ objT (.left i)) hobjT_left) :=
    modCatLiftCocone (modCatSmallFullInclFF T) ((modCatOrdinary k).mapCocone c)
      (fun i ↦ objT (.left i)) hobjT_left
      (objT (.right ⟨0⟩)) (hobjT (.right ⟨0⟩))
  have hExt : ordinaryRightConeExtension cT ⋙ modCatSmallFullInclFunctor T =
      modCatRightConeExt c ⋙ modCatOrdinary k :=
    (modCatLiftCocone_extension _ _ _ _ _ _).trans (modCatRightConeExt_mapCocone_u c _)
  have hNerveComp : (uliftRightConeIso (nerve I)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialRightConeFunctor.map (discreteIndexNerveMap I) ≫
        (ordinaryStrictCocone cT).nerve) ≫
      modCatSmallFullNerveMap T = modCatCoconeNerve c := by
    rw [ordinaryStrictCocone_nerve, Functor.map_comp, Category.assoc, modCatSmallFullNerveMap]
    erw [modCat_liftedStrictDiagramNerve_comp (modCatSmallFullInclusion T)
      (ordinaryRightConeExtension cT)]
    rw [← Functor.assoc, hExt, hCoconeEq]
    simp only [liftedRightConeIso, Iso.trans_inv, Functor.mapIso_inv, uliftRightConeIso,
      Category.assoc, Functor.assoc]
  have hCorest : (uliftRightConeIso (nerve I)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialRightConeFunctor.map (discreteIndexNerveMap I) ≫
        (ordinaryStrictCocone cT).nerve) ≫
      (modCatSmallFullNerveIso T).hom = q' := by
    apply (cancel_mono (fullSubcategory (ModCat k) (vertexObjectProperty T)).ι).1
    rw [Category.assoc, Category.assoc, modCatSmallFullNerveIso_hom_ι, hNerveComp]
    exact hq'.symm
  rw [← hCorest, ← Category.assoc, isColimitDiagram_postcomp_iso_modCat, isColimitDiagram_ulift_iff]
  unfold discreteIndexNerveMap
  rw [← discreteSimplicialNerveIso_hom]
  apply (isColimitDiagram_iff_of_iso (discreteSimplicialNerveIso I) _).1
  have hK : ∀ x y : ModCatSmallFull T, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦
    kanComplex_mappingSimplicialSet _ _
  let : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I))) :=
    hasTerminal_nativePresheaves _
  apply ((ordinaryStrictCocone cT).isColimitDiagram_nerve_iff_exhibitsHomotopyColimit hK
    kanComplex_discreteSimplicialIndex).2
  apply (DiscreteIndex.exhibitsHomotopyColimit_iff cT).2
  intro W
  have hInclContra : (modCatSmallFullInclFunctor T).op ⋙
      (eHomFunctor SSet.{u} _).flip.obj ((modCatSmallFullInclFunctor T).obj W) =
      (eHomFunctor SSet.{u} (ModCatSmallFull T)).flip.obj W := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
    rw [Functor.comp_map, Functor.op_map, modCatSmallFullInclFunctor_map,
      eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hOrigContra : (modCatOrdinary k).op ⋙
      (eHomFunctor SSet.{u} _).flip.obj ((modCatSmallFullInclFunctor T).obj W) =
      (eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj
        (ForgetEnrichment.to SSet.{u} ((modCatSmallFullInclFunctor T).obj W)) := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
    rw [Functor.comp_map, Functor.op_map, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  have hEqDiag := congrArg (fun E ↦ E.op ⋙
    (eHomFunctor SSet.{u} _).flip.obj ((modCatSmallFullInclFunctor T).obj W)) hExt
  change (ordinaryRightConeExtension cT).op ⋙ (modCatSmallFullInclFunctor T).op ⋙
      (eHomFunctor SSet.{u} _).flip.obj ((modCatSmallFullInclFunctor T).obj W) =
    (modCatRightConeExt c).op ⋙ (modCatOrdinary k).op ⋙
      (eHomFunctor SSet.{u} _).flip.obj ((modCatSmallFullInclFunctor T).obj W) at hEqDiag
  rw [hInclContra, hOrigContra] at hEqDiag
  have hConeEq := congrArg (fun E ↦ (⟨_, E.mapCone (modCatRightEdges I).op⟩ :
    Σ G : Iᵒᵖ ⥤ SSet.{u}, Cone G)) hEqDiag
  have hHomLim := congrArg (fun p : Σ G : Iᵒᵖ ⥤ SSet.{u}, Cone G ↦
    letI := kanQuillenModelCategory.{u}; IsHomotopyLimit p.2) hConeEq
  exact hHomLim.mpr (hc (ForgetEnrichment.to SSet.{u} ((modCatSmallFullInclFunctor T).obj W)))

set_option backward.isDefEq.respectTransparency false in
/-- **Limit recognition in `ModCat k`** (via HTT Theorem 4.2.4.1 on small full subcategories):
a cone `c : Cone F` in `ChainComplex (ModuleCat.{u} k) ℤ` gives a limit diagram in `ModCat k`
if its covariant mapping-space cone `Map(W, -)(c)` is a Kan–Quillen homotopy limit in `SSet.{u}`
for every chain complex `W`. -/
theorem isLimitDiagram_modCat_of_forall_isHomotopyLimit {I : Type u} [SmallCategory I]
    {F : I ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Cone F)
    (hc : ∀ W : ChainComplex (ModuleCat.{u} k) ℤ,
      letI := chainComplexSimplicialCategory (ModuleCat.{u} k)
      letI := kanQuillenModelCategory.{u}
      IsHomotopyLimit ((enrichedHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) W).mapCone c)) :
    IsLimitDiagram (modCatConeNerve c) := by
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  apply isLimitDiagram_of_forall_finite_fullSubcategory
  intro S hS q' hq'
  let V := Set.range ((modCatConeNerve c).app (op ⦋0⦌))
  let := small_vertices_of_uliftIso (uliftLeftConeIso.{u, u + 1} (nerve I))
  let : Small.{u} V := small_range _
  let : Finite S := hS
  let T : Set ((ModCat k) _⦋0⦌) := V ∪ S
  let : Small.{u} T := small_union V S
  have hT : V ⊆ T := Set.subset_union_left
  have hConeEq : modCatConeNerve c =
      (liftedLeftConeIso I).inv ≫
        liftedStrictDiagramNerve (modCatLeftConeExt c ⋙ liftedModCatOrdinary k) ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom := by
    unfold modCatConeNerve strictConeNerve
    rw [Category.assoc, modCatLeftConeExt_mapCone]
  have hVert : ∀ j : Join.{u, u, u, u} (ULift.{u} (Fin 1)) I,
      modCatVertexObject ((modCatConeNerve c).app (op ⦋0⦌)
        ((liftedLeftConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j)))) =
      (modCatOrdinary k).obj ((modCatLeftConeExt c).obj j) := fun j ↦ by
    rw [hConeEq]
    change simplicialNerveVertexEquiv (ChainComplex (ModuleCat.{u} k) ℤ)
      ((simplicialNerveEnrichmentULiftIso.{u, u + 1} (ChainComplex (ModuleCat.{u} k) ℤ)).hom.app (op ⦋0⦌)
        ((liftedStrictDiagramNerve (modCatLeftConeExt c ⋙ liftedModCatOrdinary k)).app (op ⦋0⦌)
          ((liftedLeftConeIso I).inv.app (op ⦋0⦌)
            ((liftedLeftConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j)))))) = _
    rw [Iso.hom_inv_id_app_apply, simplicialNerveEnrichmentULiftIso_vertex,
      coherentNerveVertexEquiv_eval, liftedStrictDiagramNerve_vertex]
    rfl
  let objT (j : Join.{u, u, u, u} (ULift.{u} (Fin 1)) I) : ModCatSmallFull T :=
    equivShrink T ⟨(modCatConeNerve c).app (op ⦋0⦌)
      ((liftedLeftConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j))), hT ⟨_, rfl⟩⟩
  have hobjT (j : Join.{u, u, u, u} (ULift.{u} (Fin 1)) I) :
      (modCatSmallFullInclFunctor T).obj (objT j) =
      (modCatOrdinary k).obj ((modCatLeftConeExt c).obj j) := by
    change modCatVertexObject ((equivShrink T).symm (equivShrink T _)).1 = _
    rw [Equiv.symm_apply_apply]
    exact hVert j
  have hobjT_right (i : I) :
      (modCatSmallFullInclFunctor T).obj (objT (.right i)) = (F ⋙ modCatOrdinary k).obj i :=
    hobjT (.right i)
  let cT : Cone (modCatLiftDiagram (F := F ⋙ modCatOrdinary k) (modCatSmallFullInclFF T)
      (fun i ↦ objT (.right i)) hobjT_right) :=
    modCatLiftCone (modCatSmallFullInclFF T) ((modCatOrdinary k).mapCone c)
      (fun i ↦ objT (.right i)) hobjT_right
      (objT (.left ⟨0⟩)) (hobjT (.left ⟨0⟩))
  have hExt : ordinaryLeftConeExtension cT ⋙ modCatSmallFullInclFunctor T =
      modCatLeftConeExt c ⋙ modCatOrdinary k :=
    (modCatLiftCone_extension _ _ _ _ _ _).trans (modCatLeftConeExt_mapCone_u c _)
  have hNerveComp : (uliftLeftConeIso (nerve I)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeFunctor.map (discreteIndexNerveMap I) ≫
        (ordinaryStrictCone cT).nerve) ≫
      modCatSmallFullNerveMap T = modCatConeNerve c := by
    rw [ordinaryStrictCone_nerve, Functor.map_comp, Category.assoc, modCatSmallFullNerveMap]
    erw [modCat_liftedStrictDiagramNerve_comp (modCatSmallFullInclusion T)
      (ordinaryLeftConeExtension cT)]
    rw [← Functor.assoc, hExt, hConeEq]
    have hL : liftedLeftConeIso.{u, u + 1} I =
        (SSet.uliftFunctor.{u + 1, u}).mapIso (ordinaryLeftConeNerveIso I) ≪≫
          uliftLeftConeIso (nerve I) := Iso.ext rfl
    rw [hL, Iso.trans_inv, Functor.mapIso_inv, Category.assoc, Functor.assoc]
  have hCorest : (uliftLeftConeIso (nerve I)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeFunctor.map (discreteIndexNerveMap I) ≫
        (ordinaryStrictCone cT).nerve) ≫
      (modCatSmallFullNerveIso T).hom = q' := by
    apply (cancel_mono (fullSubcategory (ModCat k) (vertexObjectProperty T)).ι).1
    rw [Category.assoc, Category.assoc, modCatSmallFullNerveIso_hom_ι, hNerveComp]
    exact hq'.symm
  rw [← hCorest, ← Category.assoc, ← isLimitDiagram_iff_postcomp_iso_aux, isLimitDiagram_ulift_iff]
  unfold discreteIndexNerveMap
  rw [← discreteSimplicialNerveIso_hom]
  apply (isLimitDiagram_iff_of_iso (discreteSimplicialNerveIso I) _).1
  have hK : ∀ x y : ModCatSmallFull T, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦
    kanComplex_mappingSimplicialSet _ _
  let : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I)ᵒᵖ)) :=
    hasTerminal_nativePresheaves _
  apply ((ordinaryStrictCone cT).isLimitDiagram_nerve_iff_exhibitsHomotopyLimit
    kanComplex_discreteSimplicialIndex hK).2
  apply (DiscreteIndex.exhibitsHomotopyLimit_iff cT).2
  intro W
  have hInclCov : modCatSmallFullInclFunctor T ⋙
      enrichedHomFunctor SSet.{u} _ ((modCatSmallFullInclFunctor T).obj W) =
      enrichedHomFunctor SSet.{u} (ModCatSmallFull T) W := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
    rw [Functor.comp_map, modCatSmallFullInclFunctor_map,
      eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hOrigCov : modCatOrdinary k ⋙
      enrichedHomFunctor SSet.{u} _ ((modCatSmallFullInclFunctor T).obj W) =
      enrichedHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)
        (ForgetEnrichment.to SSet.{u} ((modCatSmallFullInclFunctor T).obj W)) := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
    rw [Functor.comp_map, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hEqDiag := congrArg (fun E ↦ E ⋙
    enrichedHomFunctor SSet.{u} _ ((modCatSmallFullInclFunctor T).obj W)) hExt
  rw [Functor.assoc, Functor.assoc, hInclCov, hOrigCov] at hEqDiag
  have hConeEq := congrArg (fun E ↦ (⟨_, E.mapCone (modCatLeftEdges I)⟩ :
    Σ G : I ⥤ SSet.{u}, Cone G)) hEqDiag
  have hHomLim := congrArg (fun p : Σ G : I ⥤ SSet.{u}, Cone G ↦
    letI := kanQuillenModelCategory.{u}; IsHomotopyLimit p.2) hConeEq
  exact hHomLim.mpr (hc (ForgetEnrichment.to SSet.{u} ((modCatSmallFullInclFunctor T).obj W)))

/-- **Derived filtered colimits in `ModCat k`**: for any field `k`, any filtered small category `J`,
any diagram `F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ`, and any cocone `c : Cocone F` whose
comparison `colimit.desc F c` is a quasi-isomorphism, `modCatCoconeNerve c` is a colimit diagram
in `ModCat k`. -/
theorem isColimitDiagram_filtered_modCat {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J]
    {F : J ⥤ ChainComplex (ModuleCat.{u} k) ℤ} (c : Cocone F)
    (hc : QuasiIso (colimit.desc F c)) :
    IsColimitDiagram (modCatCoconeNerve c) :=
  isColimitDiagram_modCat_of_forall_isHomotopyLimit c
    (fun W ↦ isHomotopyLimit_mappingSimplicialSet_of_filtered_quasiIso c hc W)

end ModCatRecognition

/-! #### Part 5.5: Unconditional `LinearMap.flip` duality & Borel–Moore filtered-union descent -/

section DualMappingAndBorelMooreDescent

variable (k : Type u) [Field k]

/-- Embedding of `ℕ`-indexed cochain complexes into `ℤ`-indexed chain complexes placing `C.X n` in
homological degree `-n` and `PUnit` in positive degrees `m > 0`. -/
def cochainToChainObj (C : CochainComplex (ModuleCat.{u} k) ℕ) :
    ChainComplex (ModuleCat.{u} k) ℤ where
  X
    | Int.ofNat 0 => C.X 0
    | Int.ofNat (_ + 1) => ModuleCat.of k PUnit.{u + 1}
    | Int.negSucc m => C.X (m + 1)
  d
    | Int.ofNat 0, Int.negSucc 0 => C.d 0 1
    | Int.negSucc a, Int.negSucc b =>
        if h : b = a + 1 then C.d (a + 1) (a + 2) ≫ eqToHom (by rw [h]) else 0
    | _, _ => 0
  shape i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    cases i with
    | ofNat a =>
      cases a with
      | zero =>
        cases j with
        | ofNat _ => rfl
        | negSucc b =>
          cases b with
          | zero => exact (hij rfl).elim
          | succ _ => rfl
      | succ _ => rfl
    | negSucc a =>
      cases j with
      | ofNat _ => rfl
      | negSucc b =>
        have hne : b ≠ a + 1 := by omega
        simp [hne]
  d_comp_d' i j l hij hjl := by
    cases i with
    | ofNat a =>
      cases a with
      | zero =>
        cases j with
        | ofNat _ => exact Limits.zero_comp
        | negSucc b =>
          cases b with
          | zero =>
            cases l with
            | ofNat _ => exact Limits.comp_zero
            | negSucc c =>
              simp only [ComplexShape.down_Rel] at hij hjl
              have hc : c = 1 := by omega
              subst hc
              change C.d 0 1 ≫ (C.d 1 2 ≫ eqToHom rfl) = 0
              simp
          | succ _ => exact Limits.zero_comp
      | succ _ => exact Limits.zero_comp
    | negSucc a =>
      cases j with
      | ofNat _ => exact Limits.zero_comp
      | negSucc b =>
        cases l with
        | ofNat _ => exact Limits.comp_zero
        | negSucc c =>
          simp only [ComplexShape.down_Rel] at hij hjl
          have hb : b = a + 1 := by omega
          have hc : c = b + 1 := by omega
          subst hb; subst hc
          simp

/-- Functorial action of `cochainToChainObj` on cochain maps. -/
def cochainToChainMap {C D : CochainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) :
    cochainToChainObj k C ⟶ cochainToChainObj k D where
  f
    | Int.ofNat 0 => f.f 0
    | Int.ofNat (_ + 1) => 0
    | Int.negSucc m => f.f (m + 1)
  comm' i j hij := by
    cases i with
    | ofNat a =>
      cases a with
      | zero =>
        cases j with
        | ofNat _ =>
          change f.f 0 ≫ (0 : D.X 0 ⟶ _) = (0 : C.X 0 ⟶ _) ≫ _
          simp
        | negSucc b =>
          cases b with
          | zero => exact f.comm 0 1
          | succ _ =>
            change f.f 0 ≫ (0 : D.X 0 ⟶ _) = (0 : C.X 0 ⟶ _) ≫ _
            rw [Limits.comp_zero, Limits.zero_comp]
      | succ _ =>
        change (0 : ModuleCat.of k PUnit.{u + 1} ⟶ _) ≫ _ = (0 : ModuleCat.of k PUnit.{u + 1} ⟶ _) ≫ _
        simp
    | negSucc a =>
      cases j with
      | ofNat _ =>
        change f.f (a + 1) ≫ (0 : D.X (a + 1) ⟶ _) = (0 : C.X (a + 1) ⟶ _) ≫ _
        simp
      | negSucc b =>
        simp only [ComplexShape.down_Rel] at hij
        have hb : b = a + 1 := by omega
        subst hb
        simp [cochainToChainObj]

/-- Exact, colimit-preserving functor `CochainComplex (ModuleCat.{u} k) ℕ ⥤
ChainComplex (ModuleCat.{u} k) ℤ` placing `C.X n` in homological degree `-n`. -/
abbrev cochainToChainFunctor :
    CochainComplex (ModuleCat.{u} k) ℕ ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj := cochainToChainObj k
  map := cochainToChainMap k
  map_id C := by
    apply HomologicalComplex.hom_ext; intro i
    cases i with
    | ofNat a =>
      cases a with
      | zero => rfl
      | succ _ => apply ModuleCat.hom_ext; exact LinearMap.ext fun _ ↦ rfl
    | negSucc _ => rfl
  map_comp f g := by
    apply HomologicalComplex.hom_ext; intro i
    cases i with
    | ofNat a =>
      cases a with
      | zero => rfl
      | succ _ => apply ModuleCat.hom_ext; exact LinearMap.ext fun _ ↦ rfl
    | negSucc _ => rfl

/-- `cochainToChainFunctor k` preserves colimits of any small shape `J`. -/
theorem preservesColimitsOfShape_cochainToChainFunctor {J : Type u} [SmallCategory J] :
    PreservesColimitsOfShape J (cochainToChainFunctor k) := by
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨HomologicalComplex.isColimitOfEval _ _ fun i ↦ ?_⟩
  cases i with
  | ofNat a =>
    cases a with
    | zero =>
      exact isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) 0) hc
    | succ m =>
      let hZero : IsZero (ModuleCat.of k PUnit.{u + 1}) :=
        ModuleCat.isZero_iff_subsingleton.2 inferInstance
      exact
        { desc := fun _ ↦ hZero.to_ _
          fac := fun _ _ ↦ hZero.eq_of_src _ _
          uniq := fun _ _ _ ↦ hZero.eq_of_src _ _ }
  | negSucc m =>
    exact isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℕ) (m + 1)) hc

private theorem d_comp_eqToHom_hc {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} k) c) {a b b' : ι} (h : b = b') :
    K.d a b ≫ eqToHom (congrArg K.X h) = K.d a b' := by
  subst h; simp

private theorem eqToHom_comp_d_hc {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} k) c) {a a' b : ι} (h : a = a') :
    eqToHom (congrArg K.X h) ≫ K.d a' b = K.d a b := by
  subst h; simp

/-- `cochainToChainFunctor k` preserves quasi-isomorphisms. -/
theorem quasiIso_cochainToChainFunctor_map {C D : CochainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) (hf : QuasiIso f) :
    QuasiIso ((cochainToChainFunctor k).map f) := by
  rw [quasiIso_iff] at hf ⊢
  intro i
  cases i with
  | ofNat a =>
    cases a with
    | zero =>
      have h0 := hf 0
      rw [quasiIsoAt_iff_isIso_homologyMap] at h0 ⊢
      have : IsIso (HomologicalComplex.homologyMap f 0) := h0
      have hnextZ : (ComplexShape.down ℤ).next 0 = -1 := ComplexShape.next_eq' _ (by simp)
      have hnextN : (ComplexShape.up ℕ).next 0 = 1 := ComplexShape.next_eq' _ (by simp)
      have hprevZ : (ComplexShape.down ℤ).prev 0 = 1 := ComplexShape.prev_eq' _ (by simp)
      have hprevN : (ComplexShape.up ℕ).prev 0 = 0 := by simp [ComplexShape.prev]
      have hkerEqZ (E : CochainComplex (ModuleCat.{u} k) ℕ) :
          LinearMap.ker (((cochainToChainObj k E).sc 0).g.hom) = LinearMap.ker (E.d 0 1).hom := by
        ext x
        change (((cochainToChainObj k E).sc 0).g).hom x = 0 ↔ (E.d 0 1).hom x = 0
        have hd := ConcreteCategory.congr_hom
          (d_comp_eqToHom_hc k (cochainToChainObj k E) (a := 0) hnextZ) x
        change (eqToHom (congrArg (cochainToChainObj k E).X hnextZ)).hom
            ((((cochainToChainObj k E).sc 0).g).hom x) = (E.d 0 1).hom x at hd
        constructor
        · intro hx; rw [← hd, hx, map_zero]; rfl
        · intro hx
          apply (ConcreteCategory.bijective_of_isIso
            (eqToHom (congrArg (cochainToChainObj k E).X hnextZ))).1
          rw [map_zero, hd, hx]; rfl
      have hkerEqN (E : CochainComplex (ModuleCat.{u} k) ℕ) :
          LinearMap.ker ((E.sc 0).g.hom) = LinearMap.ker (E.d 0 1).hom := by
        ext x
        change ((E.sc 0).g).hom x = 0 ↔ (E.d 0 1).hom x = 0
        have hd := ConcreteCategory.congr_hom (d_comp_eqToHom_hc k E (a := 0) hnextN) x
        change (eqToHom (congrArg E.X hnextN)).hom (((E.sc 0).g).hom x) = (E.d 0 1).hom x at hd
        constructor
        · intro hx; rw [← hd, hx, map_zero]
        · intro hx
          apply (ConcreteCategory.bijective_of_isIso (eqToHom (congrArg E.X hnextN))).1
          rw [map_zero, hd, hx]
      have hfZeroZ (E : CochainComplex (ModuleCat.{u} k) ℕ) :
          ((cochainToChainObj k E).sc 0).f = 0 := by
        have hd := eqToHom_comp_d_hc k (cochainToChainObj k E) (b := 0) hprevZ.symm
        have h0' : (cochainToChainObj k E).d 1 0 = 0 := rfl
        rw [h0'] at hd
        exact (cancel_epi (eqToHom (congrArg (cochainToChainObj k E).X hprevZ.symm))).1
          (hd.trans (Limits.comp_zero).symm)
      have hfZeroN (E : CochainComplex (ModuleCat.{u} k) ℕ) : (E.sc 0).f = 0 :=
        E.shape _ _ (by simp [hprevN])
      have hRangeBot {S : ShortComplex (ModuleCat.{u} k)} (hSf : S.f = 0) :
          LinearMap.range S.moduleCatToCycles = ⊥ := by
        ext ⟨x, hx⟩
        simp only [Submodule.mem_bot, LinearMap.mem_range, Submodule.mk_eq_zero]
        constructor
        · rintro ⟨a, ha⟩
          have ha' : (S.f.hom a) = x := congrArg Subtype.val ha
          rw [hSf] at ha'; exact ha'.symm
        · intro hx0; refine ⟨0, Subtype.ext ?_⟩; simp [hx0]
      let hIsoKer {S : ShortComplex (ModuleCat.{u} k)} (hSf : S.f = 0) :
          S.homology ≅ ModuleCat.of k (LinearMap.ker S.g.hom) :=
        S.moduleCatHomologyIso ≪≫ (Submodule.quotEquivOfEqBot _ (hRangeBot hSf)).toModuleIso
      have hIsoKer_π {S : ShortComplex (ModuleCat.{u} k)} (hSf : S.f = 0)
          (z : LinearMap.ker S.g.hom) :
          ((hIsoKer hSf).hom.hom (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z))).1 = z.1 := by
        have hc : S.moduleCatHomologyIso.hom.hom
            (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z)) =
            S.moduleCatLeftHomologyData.π.hom z :=
          ConcreteCategory.congr_hom S.moduleCatHomologyIso.inv_hom_id _
        change ((Submodule.quotEquivOfEqBot _ (hRangeBot hSf)).toModuleIso.hom.hom
          (S.moduleCatHomologyIso.hom.hom
            (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z)))).1 = z.1
        rw [hc]
        rfl
      have hCyclesNat : ∀ {A B : ShortComplex (ModuleCat.{u} k)} (φ : A ⟶ B)
          (hAf : A.f = 0) (hBf : B.f = 0) (z : LinearMap.ker A.g.hom),
          ((hIsoKer hBf).hom.hom ((ShortComplex.homologyMap φ).hom
            ((hIsoKer hAf).inv.hom z))).1 = φ.τ₂.hom z.1 := by
        intro A B φ hAf hBf z
        have hzInv : (hIsoKer hAf).inv.hom z =
            A.moduleCatHomologyIso.inv.hom (A.moduleCatLeftHomologyData.π.hom z) := rfl
        rw [hzInv]
        have h1 := ConcreteCategory.congr_hom A.moduleCatCyclesIso_inv_π z
        change A.homologyπ.hom (A.moduleCatCyclesIso.inv.hom z) =
          A.moduleCatHomologyIso.inv.hom (A.moduleCatLeftHomologyData.π.hom z) at h1
        rw [← h1]
        have h2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ)
          (A.moduleCatCyclesIso.inv.hom z)
        change (ShortComplex.homologyMap φ).hom (A.homologyπ.hom _) =
          B.homologyπ.hom ((ShortComplex.cyclesMap φ).hom _) at h2
        rw [h2]
        have h3 := ConcreteCategory.congr_hom B.π_moduleCatCyclesIso_hom
          ((ShortComplex.cyclesMap φ).hom (A.moduleCatCyclesIso.inv.hom z))
        change B.moduleCatHomologyIso.hom.hom (B.homologyπ.hom _) =
          B.moduleCatLeftHomologyData.π.hom (B.moduleCatCyclesIso.hom.hom _) at h3
        have h4 : B.homologyπ.hom ((ShortComplex.cyclesMap φ).hom (A.moduleCatCyclesIso.inv.hom z)) =
            B.moduleCatHomologyIso.inv.hom (B.moduleCatLeftHomologyData.π.hom
              (B.moduleCatCyclesIso.hom.hom ((ShortComplex.cyclesMap φ).hom
                (A.moduleCatCyclesIso.inv.hom z)))) := by
          apply (ConcreteCategory.bijective_of_isIso B.moduleCatHomologyIso.hom).1
          rw [h3]
          exact (ConcreteCategory.congr_hom B.moduleCatHomologyIso.inv_hom_id _).symm
        rw [h4, hIsoKer_π hBf]
        let cycB := (ShortComplex.cyclesMap φ).hom (A.moduleCatCyclesIso.inv.hom z)
        have h5 : (B.moduleCatCyclesIso.hom.hom cycB).1 = B.iCycles.hom cycB := by
          have hinv := ConcreteCategory.congr_hom B.moduleCatCyclesIso_inv_iCycles
            (B.moduleCatCyclesIso.hom.hom cycB)
          have hcan : B.moduleCatCyclesIso.inv.hom (B.moduleCatCyclesIso.hom.hom cycB) = cycB :=
            ConcreteCategory.congr_hom B.moduleCatCyclesIso.hom_inv_id cycB
          change B.iCycles.hom (B.moduleCatCyclesIso.inv.hom (B.moduleCatCyclesIso.hom.hom cycB)) =
            (B.moduleCatCyclesIso.hom.hom cycB).1 at hinv
          rw [hcan] at hinv
          exact hinv.symm
        have h6 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ)
          (A.moduleCatCyclesIso.inv.hom z)
        have h7 := ConcreteCategory.congr_hom A.moduleCatCyclesIso_inv_iCycles z
        exact h5.trans (h6.trans (congrArg φ.τ₂.hom h7))
      let eZ (E : CochainComplex (ModuleCat.{u} k) ℕ) :
          ((cochainToChainObj k E).sc 0).homology ≅ ModuleCat.of k (LinearMap.ker (E.d 0 1).hom) :=
        hIsoKer (hfZeroZ E) ≪≫ (LinearEquiv.ofEq _ _ (hkerEqZ E)).toModuleIso
      let eN (E : CochainComplex (ModuleCat.{u} k) ℕ) :
          (E.sc 0).homology ≅ ModuleCat.of k (LinearMap.ker (E.d 0 1).hom) :=
        hIsoKer (hfZeroN E) ≪≫ (LinearEquiv.ofEq _ _ (hkerEqN E)).toModuleIso
      have hcomm : (eZ C).inv ≫ HomologicalComplex.homologyMap ((cochainToChainFunctor k).map f) 0 ≫ (eZ D).hom =
          (eN C).inv ≫ HomologicalComplex.homologyMap f 0 ≫ (eN D).hom := by
        apply ConcreteCategory.hom_ext; intro z; apply Subtype.ext
        let zZ : LinearMap.ker (((cochainToChainObj k C).sc 0).g.hom) :=
          ⟨z.1, (hkerEqZ C).symm ▸ z.2⟩
        let zN : LinearMap.ker ((C.sc 0).g.hom) :=
          ⟨z.1, (hkerEqN C).symm ▸ z.2⟩
        have hL := hCyclesNat
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) (.down ℤ) 0).map
            ((cochainToChainFunctor k).map f))
          (hfZeroZ C) (hfZeroZ D) zZ
        have hR := hCyclesNat
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) (.up ℕ) 0).map f)
          (hfZeroN C) (hfZeroN D) zN
        exact hL.trans hR.symm
      have hEq : HomologicalComplex.homologyMap ((cochainToChainFunctor k).map f) 0 =
          (eZ C).hom ≫ ((eN C).inv ≫ HomologicalComplex.homologyMap f 0 ≫ (eN D).hom) ≫ (eZ D).inv := by
        rw [← hcomm, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Iso.hom_inv_id_assoc]
      change IsIso (HomologicalComplex.homologyMap ((cochainToChainFunctor k).map f) 0)
      rw [hEq]; infer_instance
    | succ m =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have hZC : IsZero (((cochainToChainObj k C).sc (Int.ofNat (m + 1))).homology) :=
        ShortComplex.isZero_homology_of_isZero_X₂ _
          (ModuleCat.isZero_iff_subsingleton.2 (inferInstanceAs (Subsingleton PUnit.{u + 1})))
      have hZD : IsZero (((cochainToChainObj k D).sc (Int.ofNat (m + 1))).homology) :=
        ShortComplex.isZero_homology_of_isZero_X₂ _
          (ModuleCat.isZero_iff_subsingleton.2 (inferInstanceAs (Subsingleton PUnit.{u + 1})))
      exact ⟨0, hZC.eq_of_src _ _, hZD.eq_of_src _ _⟩
  | negSucc m =>
    have hm := hf (m + 1)
    rw [quasiIsoAt_iff_isIso_homologyMap] at hm ⊢
    have : IsIso (HomologicalComplex.homologyMap f (m + 1)) := hm
    have hprevZ : (ComplexShape.down ℤ).prev (Int.negSucc m) = -(m : ℤ) :=
      ComplexShape.prev_eq' _ (by simp [ComplexShape.down_Rel])
    have hnextZ : (ComplexShape.down ℤ).next (Int.negSucc m) = Int.negSucc (m + 1) :=
      ComplexShape.next_eq' _ (by simp [ComplexShape.down_Rel]; omega)
    have hprevN : (ComplexShape.up ℕ).prev (m + 1) = m :=
      ComplexShape.prev_eq' _ (by simp)
    have hnextN : (ComplexShape.up ℕ).next (m + 1) = m + 2 :=
      ComplexShape.next_eq' _ (by simp)
    have hObjPrev (E : CochainComplex (ModuleCat.{u} k) ℕ) :
        (cochainToChainObj k E).X (-(m : ℤ)) = E.X m := by
      cases m with
      | zero => rfl
      | succ r => rfl
    let eSc (E : CochainComplex (ModuleCat.{u} k) ℕ) :
        (cochainToChainObj k E).sc (Int.negSucc m) ≅ E.sc (m + 1) :=
      ShortComplex.isoMk
        (eqToIso (congrArg (cochainToChainObj k E).X hprevZ) ≪≫
          eqToIso (hObjPrev E) ≪≫ eqToIso (congrArg E.X hprevN.symm))
        (Iso.refl _)
        (eqToIso (congrArg (cochainToChainObj k E).X hnextZ) ≪≫
          eqToIso (congrArg E.X hnextN.symm))
        (by
          simp only [Iso.trans_hom, Iso.refl_hom, Category.assoc]
          change eqToHom (congrArg (cochainToChainObj k E).X hprevZ) ≫ eqToHom (hObjPrev E) ≫
              eqToHom (congrArg E.X hprevN.symm) ≫ E.d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1) =
            (cochainToChainObj k E).d ((ComplexShape.down ℤ).prev (Int.negSucc m)) (Int.negSucc m) ≫ 𝟙 _
          rw [Category.comp_id, eqToHom_comp_d_hc k E hprevN.symm]
          have h1 := eqToHom_comp_d_hc k (cochainToChainObj k E) (b := Int.negSucc m) hprevZ
          rw [← h1]
          congr 1
          cases m with
          | zero => rfl
          | succ r =>
            have hneg : -((r + 1 : ℕ) : ℤ) = Int.negSucc r := by omega
            have hAux : ∀ (a' : ℤ) (ha : a' = Int.negSucc r),
                eqToHom (by rw [ha]; rfl : (cochainToChainObj k E).X a' = E.X (r + 1)) ≫
                  E.d (r + 1) (r + 2) =
                (cochainToChainObj k E).d a' (Int.negSucc (r + 1)) := by
              rintro _ rfl; simp [cochainToChainObj]
            exact hAux _ hneg)
        (by
          simp only [Iso.trans_hom, Iso.refl_hom]
          change 𝟙 _ ≫ E.d (m + 1) ((ComplexShape.up ℕ).next (m + 1)) =
            (cochainToChainObj k E).d (Int.negSucc m) ((ComplexShape.down ℤ).next (Int.negSucc m)) ≫
              eqToHom (congrArg (cochainToChainObj k E).X hnextZ) ≫
                eqToHom (congrArg E.X hnextN.symm)
          rw [Category.id_comp, ← Category.assoc, d_comp_eqToHom_hc k (cochainToChainObj k E) hnextZ]
          have h2 := d_comp_eqToHom_hc k E (a := m + 1) hnextN.symm
          rw [← h2]
          congr 1
          simp [cochainToChainObj])
    have hcomm : (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) (.down ℤ) (Int.negSucc m)).map
        ((cochainToChainFunctor k).map f) ≫ (eSc D).hom =
      (eSc C).hom ≫ (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) (.up ℕ) (m + 1)).map f := by
      apply ShortComplex.hom_ext
      · dsimp only [eSc, ShortComplex.isoMk, Iso.trans_hom]
        change ((cochainToChainFunctor k).map f).f ((ComplexShape.down ℤ).prev (Int.negSucc m)) ≫
            eqToHom (congrArg (cochainToChainObj k D).X hprevZ) ≫ eqToHom (hObjPrev D) ≫
              eqToHom (congrArg D.X hprevN.symm) =
          (eqToHom (congrArg (cochainToChainObj k C).X hprevZ) ≫ eqToHom (hObjPrev C) ≫
            eqToHom (congrArg C.X hprevN.symm)) ≫ f.f ((ComplexShape.up ℕ).prev (m + 1))
        have hAux : ∀ (aZ : ℤ) (aN : ℕ) (haZ : aZ = -(m : ℤ)) (haN : m = aN),
            ((cochainToChainFunctor k).map f).f aZ ≫
              eqToHom (congrArg (cochainToChainObj k D).X haZ) ≫ eqToHom (hObjPrev D) ≫
                eqToHom (congrArg D.X haN) =
            (eqToHom (congrArg (cochainToChainObj k C).X haZ) ≫ eqToHom (hObjPrev C) ≫
              eqToHom (congrArg C.X haN)) ≫ f.f aN := by
          rintro _ _ rfl rfl
          cases m with
          | zero =>
            change f.f 0 ≫ eqToHom rfl ≫ eqToHom rfl ≫ eqToHom rfl =
              (eqToHom rfl ≫ eqToHom rfl ≫ eqToHom rfl) ≫ f.f 0
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          | succ r =>
            change f.f (r + 1) ≫ eqToHom rfl ≫ eqToHom rfl ≫ eqToHom rfl =
              (eqToHom rfl ≫ eqToHom rfl ≫ eqToHom rfl) ≫ f.f (r + 1)
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hAux _ _ hprevZ hprevN.symm
      · change f.f (m + 1) ≫ 𝟙 _ = 𝟙 _ ≫ f.f (m + 1); simp
      · dsimp only [eSc, ShortComplex.isoMk, Iso.trans_hom]
        change ((cochainToChainFunctor k).map f).f ((ComplexShape.down ℤ).next (Int.negSucc m)) ≫
            eqToHom (congrArg (cochainToChainObj k D).X hnextZ) ≫
              eqToHom (congrArg D.X hnextN.symm) =
          (eqToHom (congrArg (cochainToChainObj k C).X hnextZ) ≫
            eqToHom (congrArg C.X hnextN.symm)) ≫ f.f ((ComplexShape.up ℕ).next (m + 1))
        have hAux : ∀ (bZ : ℤ) (bN : ℕ) (hbZ : bZ = Int.negSucc (m + 1)) (hbN : m + 2 = bN),
            ((cochainToChainFunctor k).map f).f bZ ≫
              eqToHom (congrArg (cochainToChainObj k D).X hbZ) ≫ eqToHom (congrArg D.X hbN) =
            (eqToHom (congrArg (cochainToChainObj k C).X hbZ) ≫ eqToHom (congrArg C.X hbN)) ≫
              f.f bN := by
          rintro _ _ rfl rfl
          change f.f (m + 2) ≫ eqToHom rfl ≫ eqToHom rfl =
            (eqToHom rfl ≫ eqToHom rfl) ≫ f.f (m + 2)
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hAux _ _ hnextZ hnextN.symm
    have hH : HomologicalComplex.homologyMap ((cochainToChainFunctor k).map f) (Int.negSucc m) =
        (ShortComplex.homologyMapIso (eSc C)).hom ≫
          HomologicalComplex.homologyMap f (m + 1) ≫
          (ShortComplex.homologyMapIso (eSc D)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap (eSc D).hom =
        ShortComplex.homologyMap (eSc C).hom ≫ ShortComplex.homologyMap _
      rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hcomm]
    rw [hH]; infer_instance

/-- Degreewise `k`-linear dual of a `ℤ`-indexed chain complex `T`: `(dualOfChain k T).X m =
Dual k (T.X (-m))` with differential `dualMap (T.d (-m₂) (-m₁))`. -/
def dualOfChain (T : ChainComplex (ModuleCat.{u} k) ℤ) :
    ChainComplex (ModuleCat.{u} k) ℤ where
  X m := ModuleCat.of k (Module.Dual k (T.X (-m)))
  d m₁ m₂ := ModuleCat.ofHom (LinearMap.dualMap (T.d (-m₂) (-m₁)).hom)
  shape m₁ m₂ h := by
    simp only [ComplexShape.down_Rel] at h
    have h' : ¬ (ComplexShape.down ℤ).Rel (-m₂) (-m₁) := by
      simp only [ComplexShape.down_Rel]; omega
    rw [T.shape (-m₂) (-m₁) h']
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
    change φ (0 : T.X (-m₁)) = 0
    exact map_zero φ
  d_comp_d' m₁ m₂ m₃ _ _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
    change φ ((T.d (-m₂) (-m₁)).hom ((T.d (-m₃) (-m₂)).hom x)) = 0
    have hdd := ConcreteCategory.congr_hom (T.d_comp_d (-m₃) (-m₂) (-m₁)) x
    change (T.d (-m₂) (-m₁)).hom ((T.d (-m₃) (-m₂)).hom x) = 0 at hdd
    rw [hdd, map_zero]

/-- Sign factor `(-1)^{n(n+1)/2} ∈ ℤˣ` making `LinearMap.flip` commute with `HomComplex.δ` on the
nose. -/
private def flipSign (n : ℤ) : ℤˣ := (n * (n + 1) / 2).negOnePow

private theorem flipSign_succ (n : ℤ) :
    flipSign (n + 1) = (n + 1).negOnePow * flipSign n := by
  dsimp only [flipSign]
  have h : (n + 1) * (n + 1 + 1) / 2 = (n + 1) + n * (n + 1) / 2 := by
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hmul, Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0), add_comm]
  rw [h, Int.negOnePow_add]

/-- Degree-by-degree `k`-linear flip equivalence between `Hom(T.X (-p), (dualChainComplex k C).X (-q))`
and `Hom((cochainToChainObj k C).X q, (dualOfChain k T).X p)`. -/
private def flipHomComponent (T : ChainComplex (ModuleCat.{u} k) ℤ)
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (a b : ℤ) :
    (T.X b ⟶ (dualChainComplex k C).X a) ≃+
      ((cochainToChainObj k C).X (-a) ⟶ (dualOfChain k T).X (-b)) := by
  cases a with
  | ofNat m =>
    have hNeg : (cochainToChainObj k C).X (-(Int.ofNat m)) = C.X m := by
      cases m with
      | zero => rfl
      | succ r => rfl
    refine
      { toFun := fun f ↦
          eqToHom hNeg ≫
            ModuleCat.ofHom (LinearMap.flip f.hom) ≫
            eqToHom (show ModuleCat.of k (Module.Dual k (T.X b)) =
              (dualOfChain k T).X (-b) by dsimp only [dualOfChain]; rw [neg_neg])
        invFun := fun g ↦
          ModuleCat.ofHom (LinearMap.flip
            ((eqToHom hNeg.symm ≫ g ≫
              eqToHom (show (dualOfChain k T).X (-b) =
                ModuleCat.of k (Module.Dual k (T.X b)) by dsimp only [dualOfChain]; rw [neg_neg])).hom))
        left_inv := fun f ↦ by
          have hEq : ∀ (X' : ModuleCat.{u} k) (hX : X' = C.X m)
              (Y' : ModuleCat.{u} k) (hY : ModuleCat.of k (Module.Dual k (T.X b)) = Y')
              (u : T.X b ⟶ ModuleCat.of k (Module.Dual k (C.X m))),
              ModuleCat.ofHom (LinearMap.flip
                ((eqToHom hX.symm ≫ eqToHom hX ≫ ModuleCat.ofHom (LinearMap.flip u.hom) ≫
                  eqToHom hY ≫ eqToHom hY.symm).hom)) = u := by
            rintro _ rfl _ rfl u
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro t; apply LinearMap.ext; intro c
            rfl
          exact hEq _ hNeg _ _ f
        right_inv := fun g ↦ by
          have hEq : ∀ (X' : ModuleCat.{u} k) (hX : X' = C.X m)
              (Y' : ModuleCat.{u} k) (hY : ModuleCat.of k (Module.Dual k (T.X b)) = Y')
              (u : X' ⟶ Y'),
              eqToHom hX ≫
                ModuleCat.ofHom (LinearMap.flip (LinearMap.flip
                  ((eqToHom hX.symm ≫ u ≫ eqToHom hY.symm).hom))) ≫
                eqToHom hY = u := by
            rintro _ rfl _ rfl u
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro c; apply LinearMap.ext; intro t
            rfl
          exact hEq _ hNeg _ _ g
        map_add' := fun f₁ f₂ ↦ by
          have hAdd : ∀ (X' : ModuleCat.{u} k) (hX : X' = C.X m)
              (Y' : ModuleCat.{u} k) (hY : ModuleCat.of k (Module.Dual k (T.X b)) = Y')
              (u₁ u₂ : T.X b ⟶ ModuleCat.of k (Module.Dual k (C.X m))),
              eqToHom hX ≫ ModuleCat.ofHom (LinearMap.flip (u₁ + u₂).hom) ≫ eqToHom hY =
                (eqToHom hX ≫ ModuleCat.ofHom (LinearMap.flip u₁.hom) ≫ eqToHom hY) +
                (eqToHom hX ≫ ModuleCat.ofHom (LinearMap.flip u₂.hom) ≫ eqToHom hY) := by
            rintro _ rfl _ rfl u₁ u₂
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro c; apply LinearMap.ext; intro t
            rfl
          exact hAdd _ hNeg _ _ f₁ f₂ }
  | negSucc m =>
    have hNeg : (cochainToChainObj k C).X (-(Int.negSucc m)) = ModuleCat.of k PUnit.{u + 1} := rfl
    refine
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun f ↦ by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
        right_inv := fun g ↦ by
          have h0 : ∀ (X' : ModuleCat.{u} k) (hX : X' = ModuleCat.of k PUnit.{u + 1})
              (u : X' ⟶ (dualOfChain k T).X (-b)), (0 : X' ⟶ _) = u := by
            rintro _ rfl u
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            cases x
            have hzero : (0 : PUnit.{u + 1}) = PUnit.unit := rfl
            rw [← hzero, map_zero, map_zero]
          exact h0 _ hNeg g
        map_add' := fun _ _ ↦ (add_zero 0).symm }

private theorem negToCochain_neg (A : ChainComplex (ModuleCat.{u} k) ℤ) (m : ℤ) :
    (negToCochain A).X (-m) = A.X m := by
  dsimp only [negToCochain]; rw [neg_neg]

private theorem flipHomComponent_comp_dualMap (T : ChainComplex (ModuleCat.{u} k) ℤ)
    {C₁ C₂ : CochainComplex (ModuleCat.{u} k) ℕ} (r₁ r₂ : ℕ) (b : ℤ)
    (dC : C₁.X r₁ ⟶ C₂.X r₂)
    (ψ : T.X b ⟶ (dualChainComplex k C₂).X (Int.ofNat r₂)) :
    flipHomComponent k T C₁ (Int.ofNat r₁) b
        (ψ ≫ ModuleCat.ofHom (LinearMap.dualMap dC.hom)) =
      eqToHom (show (cochainToChainObj k C₁).X (-(Int.ofNat r₁)) = C₁.X r₁ by cases r₁ <;> rfl) ≫
        dC ≫
        eqToHom (show C₂.X r₂ = (cochainToChainObj k C₂).X (-(Int.ofNat r₂)) by cases r₂ <;> rfl) ≫
        flipHomComponent k T C₂ (Int.ofNat r₂) b ψ := by
  have h1 : (cochainToChainObj k C₁).X (-(Int.ofNat r₁)) = C₁.X r₁ := by cases r₁ <;> rfl
  have h2 : (cochainToChainObj k C₂).X (-(Int.ofNat r₂)) = C₂.X r₂ := by cases r₂ <;> rfl
  have hCore : ∀ (X₁ : ModuleCat.{u} k) (hX₁ : X₁ = C₁.X r₁)
      (X₂ : ModuleCat.{u} k) (hX₂ : X₂ = C₂.X r₂)
      (Y : ModuleCat.{u} k) (hY : ModuleCat.of k (Module.Dual k (T.X b)) = Y)
      (u : T.X b ⟶ ModuleCat.of k (Module.Dual k (C₂.X r₂))),
      eqToHom hX₁ ≫ ModuleCat.ofHom (LinearMap.flip (u ≫ ModuleCat.ofHom (LinearMap.dualMap dC.hom)).hom) ≫
        eqToHom hY =
      eqToHom hX₁ ≫ dC ≫ eqToHom hX₂.symm ≫ eqToHom hX₂ ≫
        ModuleCat.ofHom (LinearMap.flip u.hom) ≫ eqToHom hY := by
    rintro _ rfl _ rfl _ rfl u
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c; apply LinearMap.ext; intro t
    rfl
  exact hCore _ h1 _ h2 _ _ ψ

private theorem flipHomComponent_comp_left (T : ChainComplex (ModuleCat.{u} k) ℤ)
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (r : ℕ) (b₁ b₂ : ℤ)
    (dT : T.X b₁ ⟶ T.X b₂)
    (ψ : T.X b₂ ⟶ (dualChainComplex k C).X (Int.ofNat r)) :
    flipHomComponent k T C (Int.ofNat r) b₁ (dT ≫ ψ) =
      flipHomComponent k T C (Int.ofNat r) b₂ ψ ≫
        ModuleCat.ofHom (LinearMap.dualMap
          (eqToHom (negToCochain_neg k T b₁) ≫ dT ≫ eqToHom (negToCochain_neg k T b₂).symm).hom) := by
  have h1 : (cochainToChainObj k C).X (-(Int.ofNat r)) = C.X r := by cases r <;> rfl
  have hCore : ∀ (X : ModuleCat.{u} k) (hX : X = C.X r)
      (A₁ : ModuleCat.{u} k) (hA₁ : A₁ = T.X b₁)
      (A₂ : ModuleCat.{u} k) (hA₂ : A₂ = T.X b₂)
      (u : T.X b₂ ⟶ ModuleCat.of k (Module.Dual k (C.X r))),
      eqToHom hX ≫ ModuleCat.ofHom (LinearMap.flip (dT ≫ u).hom) ≫
        eqToHom (congrArg (fun M : ModuleCat.{u} k ↦ ModuleCat.of k (Module.Dual k M)) hA₁.symm) =
      (eqToHom hX ≫ ModuleCat.ofHom (LinearMap.flip u.hom) ≫
        eqToHom (congrArg (fun M : ModuleCat.{u} k ↦ ModuleCat.of k (Module.Dual k M)) hA₂.symm)) ≫
      ModuleCat.ofHom (LinearMap.dualMap (eqToHom hA₁ ≫ dT ≫ eqToHom hA₂.symm).hom) := by
    rintro _ rfl _ rfl _ rfl u
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c; apply LinearMap.ext; intro t
    rfl
  exact hCore _ h1 _ (negToCochain_neg k T b₁) _ (negToCochain_neg k T b₂) ψ

/-- Strict cochain complex isomorphism
`homCochainComplex T (dualChainComplex k C) ≅
  homCochainComplex (cochainToChainObj k C) (dualOfChain k T)`
valid for EVERY chain complex `T` and EVERY cochain complex `C` (with no finite-dimensionality
hypothesis). -/
def homCochainDualIso (T : ChainComplex (ModuleCat.{u} k) ℤ)
    (C : CochainComplex (ModuleCat.{u} k) ℕ) :
    homCochainComplex T (dualChainComplex k C) ≅
      homCochainComplex (cochainToChainObj k C) (dualOfChain k T) := by
  let toFun (n : ℤ) :
      (homCochainComplex T (dualChainComplex k C)).X n ⟶
        (homCochainComplex (cochainToChainObj k C) (dualOfChain k T)).X n :=
    AddCommGrpCat.ofHom
      { toFun := fun z ↦ CochainComplex.HomComplex.Cochain.mk fun a b hab ↦
          flipSign n • flipHomComponent k T C a b
            (eqToHom (negToCochain_neg k T b).symm ≫ z.v (-b) (-a) (by omega) ≫
              eqToHom (negToCochain_neg k (dualChainComplex k C) a))
        map_zero' := by
          apply CochainComplex.HomComplex.Cochain.ext; intro a b hab
          rw [CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.zero_v,
            CochainComplex.HomComplex.Cochain.zero_v, Limits.zero_comp, Limits.comp_zero,
            map_zero, smul_zero]
        map_add' := fun z₁ z₂ ↦ by
          apply CochainComplex.HomComplex.Cochain.ext; intro a b hab
          rw [CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.add_v,
            CochainComplex.HomComplex.Cochain.add_v, CochainComplex.HomComplex.Cochain.mk_v,
            CochainComplex.HomComplex.Cochain.mk_v, Preadditive.add_comp, Preadditive.comp_add,
            map_add, smul_add] }
  let invFun (n : ℤ) :
      (homCochainComplex (cochainToChainObj k C) (dualOfChain k T)).X n ⟶
        (homCochainComplex T (dualChainComplex k C)).X n :=
    AddCommGrpCat.ofHom
      { toFun := fun w ↦ CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
          flipSign n • (flipHomComponent k T C (-q) (-p)).symm (w.v (-q) (-p) (by omega))
        map_zero' := by
          apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
          rw [CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.zero_v,
            CochainComplex.HomComplex.Cochain.zero_v, map_zero, smul_zero]
        map_add' := fun w₁ w₂ ↦ by
          apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
          rw [CochainComplex.HomComplex.Cochain.mk_v, CochainComplex.HomComplex.Cochain.add_v,
            CochainComplex.HomComplex.Cochain.add_v, CochainComplex.HomComplex.Cochain.mk_v,
            CochainComplex.HomComplex.Cochain.mk_v, map_add, smul_add] }
  have hunit (n : ℤ) : flipSign n * flipSign n = 1 := by
    dsimp only [flipSign]; rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_even]; exact even_two_mul _
  have hunitZ (n : ℤ) : (flipSign n : ℤ) * (flipSign n : ℤ) = 1 := by
    rw [← Units.val_mul, hunit n]; rfl
  have hInvL (n : ℤ) : toFun n ≫ invFun n = 𝟙 _ := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro z
    apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
    change flipSign n • (flipHomComponent k T C (-q) (-p)).symm
      (flipSign n • flipHomComponent k T C (-q) (-p)
        (eqToHom (negToCochain_neg k T (-p)).symm ≫ z.v (-(-p)) (-(-q)) (by omega) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C) (-q)))) = z.v p q hpq
    simp only [Units.smul_def, map_zsmul, AddEquiv.symm_apply_apply, smul_smul, hunitZ n, one_zsmul]
    have hZ : ∀ (p' q' : ℤ) (hp' : p' = p) (hq' : q' = q) (h' : p' + n = q'),
        eqToHom (congrArg (negToCochain T).X hp'.symm) ≫
          z.v p' q' h' ≫ eqToHom (congrArg (negToCochain (dualChainComplex k C)).X hq') =
        z.v p q hpq := by
      rintro _ _ rfl rfl _; simp
    exact hZ (-(-p)) (-(-q)) (neg_neg p) (neg_neg q) (by omega)
  have hInvR (n : ℤ) : invFun n ≫ toFun n = 𝟙 _ := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro w
    apply CochainComplex.HomComplex.Cochain.ext; intro a b hab
    change flipSign n • flipHomComponent k T C a b
      (eqToHom (negToCochain_neg k T b).symm ≫
        (flipSign n • (flipHomComponent k T C (-(-a)) (-(-b))).symm
          (w.v (-(-a)) (-(-b)) (by omega))) ≫
        eqToHom (negToCochain_neg k (dualChainComplex k C) a)) = w.v a b hab
    have hCore : ∀ (a' b' : ℤ) (ha' : a' = a) (hb' : b' = b) (h' : a' + n = b'),
        flipSign n • flipHomComponent k T C a b
          (eqToHom (congrArg T.X hb'.symm) ≫
            (flipSign n • (flipHomComponent k T C a' b').symm (w.v a' b' h')) ≫
            eqToHom (congrArg (dualChainComplex k C).X ha')) =
        w.v a b hab := by
      rintro _ _ rfl rfl _
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        Units.smul_def, map_zsmul, AddEquiv.apply_symm_apply, smul_smul, hunitZ n, one_zsmul]
    exact hCore (-(-a)) (-(-b)) (neg_neg a) (neg_neg b) (by omega)
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦
    { hom := toFun n
      inv := invFun n
      hom_inv_id := hInvL n
      inv_hom_id := hInvR n }) ?_
  intro n m hnm
  simp only [ComplexShape.up_Rel] at hnm
  subst hnm
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro z
  apply CochainComplex.HomComplex.Cochain.ext; intro a b hab
  apply Eq.symm
  change flipSign (n + 1) • flipHomComponent k T C a b
      (eqToHom (negToCochain_neg k T b).symm ≫
        (CochainComplex.HomComplex.δ n (n + 1) z).v (-b) (-a) (by omega) ≫
        eqToHom (negToCochain_neg k (dualChainComplex k C) a)) =
    (CochainComplex.HomComplex.δ n (n + 1) ((toFun n).hom z)).v a b hab
  rw [CochainComplex.HomComplex.δ_v n (n + 1) rfl z (-b) (-a) (by omega) (-a - 1) (-b + 1) rfl rfl,
    CochainComplex.HomComplex.δ_v n (n + 1) rfl ((toFun n).hom z) a b hab (b - 1) (a + 1) rfl rfl]
  simp only [Preadditive.add_comp, Preadditive.comp_add, map_add, smul_add]
  rw [flipSign_succ n]
  cases a with
  | negSucc r =>
    have hNeg : (cochainToChainObj k C).X (-(Int.negSucc r)) = ModuleCat.of k PUnit.{u + 1} := rfl
    have hZero : ∀ (X' : ModuleCat.{u} k) (hX : X' = ModuleCat.of k PUnit.{u + 1})
        (u v : X' ⟶ (negToCochain (dualOfChain k T)).X b), u = v := by
      rintro _ rfl u v
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      cases x
      have h0 : (0 : PUnit.{u + 1}) = PUnit.unit := rfl
      rw [← h0, map_zero, map_zero]
    exact hZero _ hNeg _ _
  | ofNat r =>
    have hab' : (r : ℤ) + (n + 1) = b := hab
    have hTerm1 : flipHomComponent k T C (Int.ofNat r) b
        (eqToHom (negToCochain_neg k T b).symm ≫
          (z.v (-b) (-(Int.ofNat r) - 1) (by omega) ≫
            (negToCochain (dualChainComplex k C)).d (-(Int.ofNat r) - 1) (-(Int.ofNat r))) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r))) =
        (negToCochain (cochainToChainObj k C)).d (Int.ofNat r) (Int.ofNat r + 1) ≫
          flipHomComponent k T C (Int.ofNat r + 1) b
            (eqToHom (negToCochain_neg k T b).symm ≫
              z.v (-b) (-(Int.ofNat r + 1)) (by omega) ≫
              eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r + 1))) := by
      have hidx : (-(Int.ofNat r) - 1 : ℤ) = -(Int.ofNat (r + 1)) := by
        simp only [Int.ofNat_eq_natCast]; omega
      have hZV : (z.v (-b) (-(Int.ofNat r) - 1) (by omega) ≫
            (negToCochain (dualChainComplex k C)).d (-(Int.ofNat r) - 1) (-(Int.ofNat r))) ≫
            eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r)) =
          (z.v (-b) (-(Int.ofNat (r + 1))) (by simp only [Int.ofNat_eq_natCast]; omega) ≫
            eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat (r + 1)))) ≫
            (dualChainComplex k C).d (Int.ofNat (r + 1)) (Int.ofNat r) := by
        have hAux : ∀ (q₁ : ℤ) (hq : q₁ = -(Int.ofNat (r + 1))) (h1 : -b + n = q₁),
            (z.v (-b) q₁ h1 ≫
              (negToCochain (dualChainComplex k C)).d q₁ (-(Int.ofNat r))) ≫
              eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r)) =
            (z.v (-b) (-(Int.ofNat (r + 1))) (by simp only [Int.ofNat_eq_natCast]; omega) ≫
              eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat (r + 1)))) ≫
              (dualChainComplex k C).d (Int.ofNat (r + 1)) (Int.ofNat r) := by
          rintro _ rfl _
          rw [Category.assoc, Category.assoc]
          congr 1
          change (dualChainComplex k C).d (-(-(Int.ofNat (r + 1)))) (-(-(Int.ofNat r))) ≫
              eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r)) =
            eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat (r + 1))) ≫
              (dualChainComplex k C).d (Int.ofNat (r + 1)) (Int.ofNat r)
          rw [d_comp_eqToHom_hc k (dualChainComplex k C) (neg_neg _),
            eqToHom_comp_d_hc k (dualChainComplex k C) (neg_neg _)]
        exact hAux _ hidx _
      have hdDual : (dualChainComplex k C).d (Int.ofNat (r + 1)) (Int.ofNat r) =
          ModuleCat.ofHom (LinearMap.dualMap (C.d r (r + 1)).hom) := by
        dsimp only [dualChainComplex]
        simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
      have hArg : eqToHom (negToCochain_neg k T b).symm ≫
            (z.v (-b) (-(Int.ofNat r) - 1) (by omega) ≫
              (negToCochain (dualChainComplex k C)).d (-(Int.ofNat r) - 1) (-(Int.ofNat r))) ≫
            eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r)) =
          (eqToHom (negToCochain_neg k T b).symm ≫
            z.v (-b) (-(Int.ofNat (r + 1))) (by simp only [Int.ofNat_eq_natCast]; omega) ≫
            eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat (r + 1)))) ≫
            ModuleCat.ofHom (LinearMap.dualMap (C.d r (r + 1)).hom) := by
        rw [hZV, ← Category.assoc, hdDual]
        rfl
      rw [hArg]
      have hFlip := flipHomComponent_comp_dualMap k T r (r + 1) b (C.d r (r + 1))
        (eqToHom (negToCochain_neg k T b).symm ≫
          z.v (-b) (-(Int.ofNat (r + 1))) (by simp only [Int.ofNat_eq_natCast]; omega) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat (r + 1))))
      erw [hFlip]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      cases r with
      | zero =>
        change eqToHom rfl ≫ C.d 0 1 ≫ eqToHom rfl = C.d 0 1
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      | succ s =>
        change eqToHom rfl ≫ C.d (s + 1) (s + 2) ≫ eqToHom rfl =
          if _ : s + 1 = s + 1 then C.d (s + 1) (s + 2) ≫ eqToHom rfl else 0
        simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
    have hTerm2 : flipHomComponent k T C (Int.ofNat r) b
        (eqToHom (negToCochain_neg k T b).symm ≫
          ((negToCochain T).d (-b) (-b + 1) ≫ z.v (-b + 1) (-(Int.ofNat r)) (by omega)) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r))) =
        flipHomComponent k T C (Int.ofNat r) (b - 1)
          (eqToHom (negToCochain_neg k T (b - 1)).symm ≫
            z.v (-(b - 1)) (-(Int.ofNat r)) (by omega) ≫
            eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r))) ≫
          (negToCochain (dualOfChain k T)).d (b - 1) b := by
      have hidx : (-b + 1 : ℤ) = -(b - 1) := by omega
      have hZV : eqToHom (negToCochain_neg k T b).symm ≫
            ((negToCochain T).d (-b) (-b + 1) ≫ z.v (-b + 1) (-(Int.ofNat r)) (by omega)) =
          T.d b (b - 1) ≫
            (eqToHom (negToCochain_neg k T (b - 1)).symm ≫
              z.v (-(b - 1)) (-(Int.ofNat r)) (by omega)) := by
        have hAux : ∀ (p₁ : ℤ) (hp : p₁ = -(b - 1)) (h1 : p₁ + n = -(Int.ofNat r)),
            eqToHom (negToCochain_neg k T b).symm ≫
              ((negToCochain T).d (-b) p₁ ≫ z.v p₁ (-(Int.ofNat r)) h1) =
            T.d b (b - 1) ≫
              (eqToHom (negToCochain_neg k T (b - 1)).symm ≫
                z.v (-(b - 1)) (-(Int.ofNat r)) (by omega)) := by
          rintro _ rfl _
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          change eqToHom (negToCochain_neg k T b).symm ≫ T.d (-(-b)) (-(-(b - 1))) =
            T.d b (b - 1) ≫ eqToHom (negToCochain_neg k T (b - 1)).symm
          rw [eqToHom_comp_d_hc k T (neg_neg b).symm,
            d_comp_eqToHom_hc k T (neg_neg (b - 1)).symm]
        exact hAux _ hidx _
      rw [← Category.assoc (eqToHom _), hZV, Category.assoc,
        flipHomComponent_comp_left k T C r b (b - 1) (T.d b (b - 1)) _]
      congr 1
      change ModuleCat.ofHom (LinearMap.dualMap
          (eqToHom (negToCochain_neg k T b) ≫ T.d b (b - 1) ≫
            eqToHom (negToCochain_neg k T (b - 1)).symm).hom) =
        ModuleCat.ofHom (LinearMap.dualMap (T.d (-(-b)) (-(-(b - 1)))).hom)
      congr 2
      have hTd : eqToHom (negToCochain_neg k T b) ≫ T.d b (b - 1) ≫
            eqToHom (negToCochain_neg k T (b - 1)).symm = T.d (-(-b)) (-(-(b - 1))) := by
        rw [d_comp_eqToHom_hc k T (neg_neg (b - 1)).symm, eqToHom_comp_d_hc k T (neg_neg b)]
      exact congrArg ModuleCat.Hom.hom hTd
    have hTerm2' : flipHomComponent k T C (Int.ofNat r) b
        (eqToHom (negToCochain_neg k T b).symm ≫
          ((n + 1).negOnePow • ((negToCochain T).d (-b) (-b + 1) ≫
            z.v (-b + 1) (-(Int.ofNat r)) (by omega))) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r))) =
        (n + 1).negOnePow • (flipHomComponent k T C (Int.ofNat r) (b - 1)
          (eqToHom (negToCochain_neg k T (b - 1)).symm ≫
            z.v (-(b - 1)) (-(Int.ofNat r)) (by omega) ≫
            eqToHom (negToCochain_neg k (dualChainComplex k C) (Int.ofNat r))) ≫
          (negToCochain (dualOfChain k T)).d (b - 1) b) := by
      simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, map_zsmul]
      exact congrArg (((n + 1).negOnePow : ℤ) • ·) hTerm2
    rw [hTerm1, hTerm2']
    dsimp only [toFun]
    change ((n + 1).negOnePow * flipSign n) • _ +
        ((n + 1).negOnePow * flipSign n) • ((n + 1).negOnePow • _) =
      (flipSign n • _) ≫ _ + (n + 1).negOnePow • (_ ≫ (flipSign n • _))
    simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    have hsq : ((n + 1).negOnePow : ℤ) * ((n + 1).negOnePow : ℤ) = 1 := by
      have : (n + 1).negOnePow * (n + 1).negOnePow = 1 := by
        rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_even]; exact even_two_mul _
      rw [← Units.val_mul, this]; rfl
    have hL2 : ((n + 1).negOnePow : ℤ) * (flipSign n : ℤ) * ((n + 1).negOnePow : ℤ) =
        (flipSign n : ℤ) := by
      calc ((n + 1).negOnePow : ℤ) * (flipSign n : ℤ) * ((n + 1).negOnePow : ℤ)
          = (((n + 1).negOnePow : ℤ) * ((n + 1).negOnePow : ℤ)) * (flipSign n : ℤ) := by ring
        _ = 1 * (flipSign n : ℤ) := by rw [hsq]
        _ = (flipSign n : ℤ) := one_mul _
    have hL1 : (((n + 1).negOnePow * flipSign n : ℤˣ) : ℤ) =
        ((n + 1).negOnePow : ℤ) * (flipSign n : ℤ) := by push_cast; rfl
    rw [hL1, hL2, add_comm]

/-- Naturality of `homCochainDualIso` in `C : CochainComplex (ModuleCat.{u} k) ℕ`. -/
theorem homCochainDualIso_naturality (T : ChainComplex (ModuleCat.{u} k) ℤ)
    {C₁ C₂ : CochainComplex (ModuleCat.{u} k) ℕ} (f : C₁ ⟶ C₂) :
    homCochainPostcomp T (dualChainComplexMap k f) ≫ (homCochainDualIso k T C₁).hom =
      (homCochainDualIso k T C₂).hom ≫
        homCochainPrecomp ((cochainToChainFunctor k).map f) (dualOfChain k T) := by
  apply HomologicalComplex.hom_ext; intro n
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro z
  apply CochainComplex.HomComplex.Cochain.ext; intro a b hab
  change flipSign n • flipHomComponent k T C₁ a b
      (eqToHom (negToCochain_neg k T b).symm ≫
        ((z.comp (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap (dualChainComplexMap k f)))
          (add_zero n)).v (-b) (-a) (by omega)) ≫
        eqToHom (negToCochain_neg k (dualChainComplex k C₁) a)) =
    ((CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap ((cochainToChainFunctor k).map f))).comp
      (((homCochainDualIso k T C₂).hom.f n).hom z) (zero_add n)).v a b hab
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero n) (-b) (-a) (-a) (by omega) (add_zero _),
    CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add n) a a b (add_zero a) hab,
    CochainComplex.HomComplex.Cochain.ofHom_v, CochainComplex.HomComplex.Cochain.ofHom_v]
  change flipSign n • flipHomComponent k T C₁ a b
      (eqToHom (negToCochain_neg k T b).symm ≫
        (z.v (-b) (-a) (by omega) ≫ (negToCochainMap (dualChainComplexMap k f)).f (-a)) ≫
        eqToHom (negToCochain_neg k (dualChainComplex k C₁) a)) =
    (negToCochainMap ((cochainToChainFunctor k).map f)).f a ≫
      (flipSign n • flipHomComponent k T C₂ a b
        (eqToHom (negToCochain_neg k T b).symm ≫ z.v (-b) (-a) (by omega) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C₂) a)))
  rw [Units.smul_def, Units.smul_def, Preadditive.comp_zsmul]
  congr 1
  cases a with
  | negSucc r =>
    have hNeg : (cochainToChainObj k C₁).X (-(Int.negSucc r)) = ModuleCat.of k PUnit.{u + 1} := rfl
    have h0 : ∀ (X' : ModuleCat.{u} k) (hX : X' = ModuleCat.of k PUnit.{u + 1})
        (u v : X' ⟶ (dualOfChain k T).X (-b)), u = v := by
      rintro _ rfl u v
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; cases x
      have hz : (0 : PUnit.{u + 1}) = PUnit.unit := rfl
      rw [← hz, map_zero, map_zero]
    exact h0 _ hNeg _ _
  | ofNat r =>
    have hF : (negToCochainMap (dualChainComplexMap k f)).f (-(Int.ofNat r)) ≫
        eqToHom (negToCochain_neg k (dualChainComplex k C₁) (Int.ofNat r)) =
        eqToHom (negToCochain_neg k (dualChainComplex k C₂) (Int.ofNat r)) ≫
          (dualChainComplexMap k f).f (Int.ofNat r) := by
      change (dualChainComplexMap k f).f (-(-(Int.ofNat r))) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C₁) (Int.ofNat r)) =
        eqToHom (negToCochain_neg k (dualChainComplex k C₂) (Int.ofNat r)) ≫
          (dualChainComplexMap k f).f (Int.ofNat r)
      have hAux : ∀ {i j : ℤ} (h : i = j),
          (dualChainComplexMap k f).f i ≫ eqToHom (congrArg (dualChainComplex k C₁).X h) =
          eqToHom (congrArg (dualChainComplex k C₂).X h) ≫ (dualChainComplexMap k f).f j := by
        rintro _ _ rfl; simp
      exact hAux (neg_neg _)
    have hArg : eqToHom (negToCochain_neg k T b).symm ≫
          (z.v (-b) (-(Int.ofNat r)) (by omega) ≫
            (negToCochainMap (dualChainComplexMap k f)).f (-(Int.ofNat r))) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C₁) (Int.ofNat r)) =
        (eqToHom (negToCochain_neg k T b).symm ≫
          z.v (-b) (-(Int.ofNat r)) (by omega) ≫
          eqToHom (negToCochain_neg k (dualChainComplex k C₂) (Int.ofNat r))) ≫
          ModuleCat.ofHom (LinearMap.dualMap (f.f r).hom) := by
      rw [Category.assoc (z.v (-b) (-(Int.ofNat r)) (by omega)), hF,
        ← Category.assoc (z.v (-b) (-(Int.ofNat r)) (by omega)), ← Category.assoc]
      rfl
    rw [hArg]
    have hFlip := flipHomComponent_comp_dualMap k T r r b (f.f r)
      (eqToHom (negToCochain_neg k T b).symm ≫ z.v (-b) (-(Int.ofNat r)) (by omega) ≫
        eqToHom (negToCochain_neg k (dualChainComplex k C₂) (Int.ofNat r)))
    erw [hFlip]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    cases r with
    | zero =>
      change eqToHom rfl ≫ f.f 0 ≫ eqToHom rfl = f.f 0
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    | succ s =>
      change eqToHom rfl ≫ f.f (s + 1) ≫ eqToHom rfl = f.f (s + 1)
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **Unconditional simplicial mapping-space duality isomorphism**: for EVERY chain complex `T`
and EVERY `ℕ`-indexed cochain complex `C` over a field `k` (with NO finite-dimensionality
assumption), `mappingSimplicialSet T (dualChainComplex k C) ≅
mappingSimplicialSet ((cochainToChainFunctor k).obj C) (dualOfChain k T)`. -/
def mappingSimplicialSet_dualChainComplex_iso (T : ChainComplex (ModuleCat.{u} k) ℤ)
    (C : CochainComplex (ModuleCat.{u} k) ℕ) :
    mappingSimplicialSet T (dualChainComplex k C) ≅
      mappingSimplicialSet ((cochainToChainFunctor k).obj C) (dualOfChain k T) :=
  let eTrunc : truncatedHomChainComplex T (dualChainComplex k C) ≅
      truncatedHomChainComplex ((cochainToChainFunctor k).obj C) (dualOfChain k T) :=
    (ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).mapIso
      (homCochainDualIso k T C)
  let eSimp : mappingSimplicialAbelianGroup T (dualChainComplex k C) ≅
      mappingSimplicialAbelianGroup ((cochainToChainFunctor k).obj C) (dualOfChain k T) :=
    CategoryTheory.Abelian.DoldKan.Γ.mapIso eTrunc
  ((Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
    (forget AddCommGrpCat.{u})).mapIso eSimp

/-- Naturality of `mappingSimplicialSet_dualChainComplex_iso` in `C`. -/
theorem mappingSimplicialSet_dualChainComplex_iso_naturality
    (T : ChainComplex (ModuleCat.{u} k) ℤ)
    {C₁ C₂ : CochainComplex (ModuleCat.{u} k) ℕ} (f : C₁ ⟶ C₂) :
    mappingSimplicialSetPostcomp T (dualChainComplexMap k f) ≫
        (mappingSimplicialSet_dualChainComplex_iso k T C₁).hom =
      (mappingSimplicialSet_dualChainComplex_iso k T C₂).hom ≫
        mappingSimplicialSetPrecomp ((cochainToChainFunctor k).map f) (dualOfChain k T) := by
  let Wf : SimplicialObject AddCommGrpCat.{u} ⥤ SSet.{u} :=
    (Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj
      (forget AddCommGrpCat.{u})
  let Tr : CochainComplex AddCommGrpCat.{u} ℤ ⥤ ChainComplex AddCommGrpCat.{u} ℕ :=
    ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}
  change Wf.map (CategoryTheory.Abelian.DoldKan.Γ.map (Tr.map (homCochainPostcomp T (dualChainComplexMap k f)))) ≫
      Wf.map (CategoryTheory.Abelian.DoldKan.Γ.map (Tr.map (homCochainDualIso k T C₁).hom)) =
    Wf.map (CategoryTheory.Abelian.DoldKan.Γ.map (Tr.map (homCochainDualIso k T C₂).hom)) ≫
      Wf.map (CategoryTheory.Abelian.DoldKan.Γ.map (Tr.map (homCochainPrecomp ((cochainToChainFunctor k).map f) (dualOfChain k T))))
  rw [← Wf.map_comp, ← Wf.map_comp,
    ← CategoryTheory.Abelian.DoldKan.Γ.map_comp, ← CategoryTheory.Abelian.DoldKan.Γ.map_comp,
    ← Tr.map_comp, ← Tr.map_comp, homCochainDualIso_naturality k T f]

private theorem isHomotopyLimit_of_cone_iso {K : Type u} [SmallCategory K]
    {G₁ G₂ : K ⥤ SSet.{u}} (e : G₁ ≅ G₂) {c₁ : Cone G₁} {c₂ : Cone G₂}
    (ePt : c₁.pt ≅ c₂.pt)
    (hcomm : ∀ j : K, ePt.hom ≫ c₂.π.app j = c₁.π.app j ≫ e.hom.app j)
    (hc₂ : letI := kanQuillenModelCategory.{u}; IsHomotopyLimit c₂) :
    letI := kanQuillenModelCategory.{u}; IsHomotopyLimit c₁ := by
  let := kanQuillenModelCategory.{u}
  obtain ⟨R⟩ := exists_injectiveFibrantReplacement_sSet G₂
  let R₁ : InjectiveFibrantReplacement G₁ :=
    ⟨R.diagram, e.hom ≫ R.hom, by
      rw [diagramWeakEquivalences_iff]
      intro j
      have : WeakEquivalence (e.hom.app j) := inferInstance
      have : WeakEquivalence (R.hom.app j) := (weakEquivalence_iff _).2 (R.weakEquivalence j)
      change WeakEquivalence (e.hom.app j ≫ R.hom.app j)
      exact inferInstance,
      R.fibrant⟩
  rw [isHomotopyLimit_kanQuillen_iff c₂ R (limit.isLimit R.diagram)] at hc₂
  rw [isHomotopyLimit_kanQuillen_iff c₁ R₁ (limit.isLimit R.diagram)]
  have hLift : (limit.isLimit R.diagram).lift ((Cone.postcompose R₁.hom).obj c₁) =
      ePt.hom ≫ (limit.isLimit R.diagram).lift ((Cone.postcompose R.hom).obj c₂) := by
    apply (limit.isLimit R.diagram).hom_ext; intro j
    rw [IsLimit.fac, Category.assoc, IsLimit.fac]
    dsimp only [Cone.postcompose, R₁, NatTrans.comp_app]
    rw [← Category.assoc, ← hcomm j, Category.assoc]
  rw [hLift]
  have : WeakEquivalence ePt.hom := inferInstance
  have : WeakEquivalence ((limit.isLimit R.diagram).lift ((Cone.postcompose R.hom).obj c₂)) :=
    (weakEquivalence_iff _).2 hc₂
  exact (weakEquivalence_iff
    (ePt.hom ≫ (limit.isLimit R.diagram).lift ((Cone.postcompose R.hom).obj c₂))).1 inferInstance

/-- **Derived filtered colimit for Borel–Moore cochains in `ModCat k`**: for any compact Hausdorff
space `X`, any field `k`, and any filtered diagram `U : J ⥤ Opens X` with union
`⨆ j, U.obj j = V`, the Borel–Moore cochain cocone `(cochainToChainFunctor k).mapCocone
(borelMooreCochainCocone U V hUV)` is a colimit diagram in `ModCat k`. -/
theorem isColimitDiagram_borelMooreCochain_filtered {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    IsColimitDiagram (modCatCoconeNerve
      ((cochainToChainFunctor k).mapCocone (borelMooreCochainCocone (k := k) U V hUV))) := by
  have : PreservesColimitsOfShape J (cochainToChainFunctor k) :=
    preservesColimitsOfShape_cochainToChainFunctor k
  let F := U ⋙ borelMooreCochainFunctor X k
  let c := borelMooreCochainCocone (k := k) U V hUV
  have hq : QuasiIso (colimit.desc (F ⋙ cochainToChainFunctor k)
      ((cochainToChainFunctor k).mapCocone c)) := by
    have hqC : QuasiIso (colimit.desc F c) := quasiIso_borelMooreCochainCocone_desc U V hUV
    have hqMap : QuasiIso ((cochainToChainFunctor k).map (colimit.desc F c)) :=
      quasiIso_cochainToChainFunctor_map k _ hqC
    have hEq : colimit.desc (F ⋙ cochainToChainFunctor k) ((cochainToChainFunctor k).mapCocone c) =
        (preservesColimitIso (cochainToChainFunctor k) F).inv ≫
          (cochainToChainFunctor k).map (colimit.desc F c) := by
      apply colimit.hom_ext; intro j
      rw [colimit.ι_desc, ι_preservesColimitIso_inv_assoc, ← CategoryTheory.Functor.map_comp,
        colimit.ι_desc]
      rfl
    rw [hEq]
    have : QuasiIso (preservesColimitIso (cochainToChainFunctor k) F).inv :=
      quasiIso_of_isIso _
    exact quasiIso_comp _ _
  exact isColimitDiagram_filtered_modCat ((cochainToChainFunctor k).mapCocone c) hq

/-- **Borel–Moore filtered-union descent in `ModCat k`** (Unit B main deliverable toward HTT
Counterexample 6.5.4.8): for any compact Hausdorff space `X`, any field `k`, and any filtered
diagram `U : J ⥤ Opens X` with union `⨆ j, U.obj j = V`, the dual Borel–Moore cone
`H_BM(V) ⟶ (H_BM(U_j))_{j ∈ Jᵒᵖ}` is a limit diagram in `ModCat k`. -/
theorem isLimitDiagram_borelMoore_filtered {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (U : J ⥤ Opens X) (V : Opens X) (hUV : (⨆ j : J, U.obj j) = V) :
    IsLimitDiagram (modCatConeNerve (borelMooreCone (k := k) U V hUV)) := by
  apply isLimitDiagram_modCat_of_forall_isHomotopyLimit
  intro T
  let := chainComplexSimplicialCategory (ModuleCat.{u} k)
  let := kanQuillenModelCategory.{u}
  have : PreservesColimitsOfShape J (cochainToChainFunctor k) :=
    preservesColimitsOfShape_cochainToChainFunctor k
  let F := U ⋙ borelMooreCochainFunctor X k
  let c := borelMooreCochainCocone (k := k) U V hUV
  have hq : QuasiIso (colimit.desc (F ⋙ cochainToChainFunctor k)
      ((cochainToChainFunctor k).mapCocone c)) := by
    have hqC : QuasiIso (colimit.desc F c) := quasiIso_borelMooreCochainCocone_desc U V hUV
    have hqMap : QuasiIso ((cochainToChainFunctor k).map (colimit.desc F c)) :=
      quasiIso_cochainToChainFunctor_map k _ hqC
    have hEq : colimit.desc (F ⋙ cochainToChainFunctor k) ((cochainToChainFunctor k).mapCocone c) =
        (preservesColimitIso (cochainToChainFunctor k) F).inv ≫
          (cochainToChainFunctor k).map (colimit.desc F c) := by
      apply colimit.hom_ext; intro j
      rw [colimit.ι_desc, ι_preservesColimitIso_inv_assoc, ← CategoryTheory.Functor.map_comp,
        colimit.ι_desc]
      rfl
    rw [hEq]
    have : QuasiIso (preservesColimitIso (cochainToChainFunctor k) F).inv :=
      quasiIso_of_isIso _
    exact quasiIso_comp _ _
  have hLimContra : IsHomotopyLimit
      (((eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj (dualOfChain k T)).mapCone
        ((cochainToChainFunctor k).mapCocone c).op) :=
    isHomotopyLimit_mappingSimplicialSet_of_filtered_quasiIso
      ((cochainToChainFunctor k).mapCocone c) hq (dualOfChain k T)
  let eDiag : (U.op ⋙ borelMooreFunctor X k) ⋙
        enrichedHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) T ≅
      (F ⋙ cochainToChainFunctor k).op ⋙
        (eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj (dualOfChain k T) :=
    NatIso.ofComponents
      (fun j ↦ mappingSimplicialSet_dualChainComplex_iso k T (F.obj j.unop))
      (fun {j₁ j₂} f ↦ by
        have hL : ((U.op ⋙ borelMooreFunctor X k) ⋙
            enrichedHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) T).map f =
            mappingSimplicialSetPostcomp T (dualChainComplexMap k (F.map f.unop)) :=
          eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp T (dualChainComplexMap k (F.map f.unop))
        have hR : ((F ⋙ cochainToChainFunctor k).op ⋙
            (eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj (dualOfChain k T)).map f =
            mappingSimplicialSetPrecomp ((cochainToChainFunctor k).map (F.map f.unop)) (dualOfChain k T) :=
          eHomWhiskerRight_eq_mappingSimplicialSetPrecomp ((cochainToChainFunctor k).map (F.map f.unop))
            (dualOfChain k T)
        rw [hL, hR]
        exact mappingSimplicialSet_dualChainComplex_iso_naturality k T (F.map f.unop))
  refine isHomotopyLimit_of_cone_iso eDiag
    (c₁ := (enrichedHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) T).mapCone
      (borelMooreCone (k := k) U V hUV))
    (c₂ := ((eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj (dualOfChain k T)).mapCone
      ((cochainToChainFunctor k).mapCocone c).op)
    (mappingSimplicialSet_dualChainComplex_iso k T c.pt) (fun j ↦ ?_) hLimContra
  have hL : ((enrichedHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ) T).mapCone
      (borelMooreCone (k := k) U V hUV)).π.app j =
      mappingSimplicialSetPostcomp T (dualChainComplexMap k (c.ι.app j.unop)) :=
    eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp T (dualChainComplexMap k (c.ι.app j.unop))
  have hR : (((eHomFunctor SSet.{u} (ChainComplex (ModuleCat.{u} k) ℤ)).flip.obj (dualOfChain k T)).mapCone
      ((cochainToChainFunctor k).mapCocone c).op).π.app j =
      mappingSimplicialSetPrecomp ((cochainToChainFunctor k).map (c.ι.app j.unop)) (dualOfChain k T) :=
    eHomWhiskerRight_eq_mappingSimplicialSetPrecomp ((cochainToChainFunctor k).map (c.ι.app j.unop))
      (dualOfChain k T)
  rw [hL, hR]
  exact (mappingSimplicialSet_dualChainComplex_iso_naturality k T (c.ι.app j.unop)).symm

end DualMappingAndBorelMooreDescent

end DerivedFilteredDescent

end HigherToposTheory.BorelMooreFilteredDescent
