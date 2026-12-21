module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.RightImageUnit
public import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter2.OvercategoryEssentialImage
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
public import HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter5.ArrowLimits
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import all Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import all HigherToposTheory.Chapter5.AdjunctionUnit
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# Target limits of a reflective localization

This proves the target limit existence used in HTT Proposition 6.2.1.1.
The comparison is constructed from the unit restricted to the supplied limit on
the right image of the diagram. It yields a split monomorphism at the apex.
The localization unit identities turn that split monomorphism into an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories hiding IsLimitCone
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory
namespace ReflectiveTargetLimits

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Chapter5.ArrowLimits

open SSet.HomotopyCategory (homMk)

private abbrev joinLeft {A B : SSet.{u}} (i : A ⟶ B) (K : SSet.{u}) :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)

private abbrev joinRight (A : SSet.{u}) {B D : SSet.{u}} (i : B ⟶ D) :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 A ×ₘ i)

private abbrev conePoint {K X : SSet.{u}} {p : K ⟶ X}
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (h : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = p) :
    Δ[0] ⟶ simplicialOvercategory p :=
  (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨c, h⟩

private theorem conePoint_val {K X : SSet.{u}} {p : K ⟶ X}
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (h : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = p) :
    (simplicialOvercategoryHomEquiv p _ (conePoint c h)).val = c := by
  rw [conePoint, Equiv.apply_symm_apply]

private theorem isLimitDiagram_iff_point {K X : SSet.{u}} [X.Quasicategory] {p : K ⟶ X}
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (h : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = p) :
    IsLimitDiagram c ↔ SimplicialMap.IsHFinal (SSet.yonedaEquiv (conePoint c h)) := by
  subst p
  rw [isLimitDiagram_iff_isHFinal]
  have hPoint : (simplicialOvercategoryVertexEquiv (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c)).symm ⟨c, rfl⟩ =
      SSet.yonedaEquiv (conePoint c rfl) := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.symm_apply_apply, conePoint_val]
  exact iff_of_eq (congrArg SimplicialMap.IsHFinal hPoint)

private theorem restrict_conePoint {A B X : SSet.{u}} (i : A ⟶ B)
    {p : B ⟶ X} (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) B ⟶ X) (h : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] B ≫ c = p) :
    conePoint c h ≫ simplicialOvercategoryRestrict i (p := p) rfl =
      conePoint (joinRight Δ[0] i ≫ c)
        (by rw [joinRight, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc, h]) := by
  apply (simplicialOvercategoryHomEquiv (i ≫ p) Δ[0]).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict, conePoint_val, conePoint_val]
  rfl

private theorem limit_restrict_iff {A B X : SSet.{u}} [X.Quasicategory]
    (i : A ⟶ B) {p : B ⟶ X} (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) B ⟶ X) (h : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] B ≫ c = p)
    (hi : categoricalEquivalences (simplicialOvercategoryRestrict i (p := p) rfl)) :
    IsLimitDiagram (joinRight Δ[0] i ≫ c) ↔ IsLimitDiagram c := by
  have hBase : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] A ≫ (joinRight Δ[0] i ≫ c) = i ≫ p := by
    rw [joinRight, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc, h]
  rw [isLimitDiagram_iff_point _ hBase, isLimitDiagram_iff_point _ h,
    ← restrict_conePoint i c h, SSet.yonedaEquiv_comp]
  exact SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hi) _

private abbrev coherentEnd (K : SSet.{u}) (v : coherentIso.{u} _⦋0⦌) :
    K ⟶ K ⊗ coherentIso.{u} := lift (𝟙 K) (SSet.const v)

private theorem leftAnodyne_coherentEnd (K : SSet.{u}) (v : coherentIso.{u} _⦋0⦌)
    (hv : leftAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})) :
    leftAnodyneExtensions (coherentEnd K v) := by
  let e : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  have hv' : leftAnodyneExtensions (e.inv ≫ SSet.const v) :=
    leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso e.inv) hv
  have he : coherentEnd K v = (ρ_ K).inv ≫ K ◁ (e.inv ≫ SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd]
      rw [← Category.assoc, ← Category.assoc]
      exact (SSet.comp_const _ v).symm
  rw [he]
  exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso (ρ_ K).inv)
    (leftAnodyneExtensions_whiskerLeft_local K _ hv')

private abbrev forward : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private def coherentCylinderIncl (K : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ K ⟶ K ⊗ coherentIso.{u} :=
  (β_ Δ[1] K).hom ≫ K ◁ forward

private theorem coherentCylinderIncl_end (K : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i K ≫ coherentCylinderIncl K =
      coherentEnd K (if i = 0 then coherentIso.x₀ else coherentIso.x₁) := by
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ forward = SSet.const coherentIso.x₀ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ forward = SSet.const coherentIso.x₁ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
  apply CartesianMonoidalCategory.hom_ext
  · simp [coherentCylinderIncl, leftCylinderEndpoint]
  · simp only [coherentCylinderIncl, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.braiding_hom_snd_assoc, leftCylinderEndpoint, lift_snd]
    fin_cases i
    · change SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ forward = SSet.const _
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K), ← stdSimplex.δ_one_eq_const,
        Category.assoc, h₀, SSet.comp_const]
      rfl
    · change SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ forward = SSet.const _
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K), ← stdSimplex.δ_zero_eq_const,
        Category.assoc, h₁, SSet.comp_const]
      rfl

private theorem coherent_restrict_trivial {K X : SSet.{u}} [X.Quasicategory]
    (D : K ⊗ coherentIso.{u} ⟶ X) (i : Fin 2) :
    trivialKanFibrations (simplicialOvercategoryRestrict
      (leftCylinderEndpoint i K ≫ coherentCylinderIncl K) (p := D) rfl) := by
  apply trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
  rw [coherentCylinderIncl_end]
  apply leftAnodyne_coherentEnd
  fin_cases i
  · simpa [coherentIso.sourceInclusion_eq_const] using leftAnodyneExtensions_coherentSource.{u}
  · simpa using leftAnodyneExtensions_coherentTarget.{u}

private theorem restrict_comp {A B D X : SSet.{u}} (i : A ⟶ B) (j : B ⟶ D) (p : D ⟶ X) :
    simplicialOvercategoryRestrict j (p := p) rfl ≫
      simplicialOvercategoryRestrict i (p := j ≫ p) rfl =
    simplicialOvercategoryRestrict (i ≫ j) (p := p) (Category.assoc _ _ _) := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict j (p := p) rfl),
    simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict (i ≫ j) (p := p) (Category.assoc _ _ _)),
    simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← Functor.map_comp, prod_comp,
    Category.id_comp]


private theorem categorical_of_trivial {A B : SSet.{u}} {f : A ⟶ B}
    (h : trivialKanFibrations f) : categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalence_of_rlp_monomorphisms h

private theorem interval_restrict_equivalence {K X : SSet.{u}} [X.Quasicategory]
    (D : K ⊗ coherentIso.{u} ⟶ X) :
    categoricalEquivalences (simplicialOvercategoryRestrict (leftCylinderEndpoint 1 K)
      (p := coherentCylinderIncl K ≫ D) rfl) := by
  let j := coherentCylinderIncl K
  let r := simplicialOvercategoryRestrict j (p := D) rfl
  have comp (i : Fin 2) : trivialKanFibrations
      (r ≫ simplicialOvercategoryRestrict (leftCylinderEndpoint i K) (p := j ≫ D) rfl) := by
    dsimp only [r]
    rw [restrict_comp]
    exact trivialKanFibrations_simplicialOvercategoryRestrict_of_eq _
      (Category.assoc _ _ _) (coherent_restrict_trivial D i)
  have h₀ := trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (leftCylinderEndpoint 0 K) (leftAnodyneExtensions_leftCylinderEndpoint_zero K)
    (p := j ≫ D) rfl
  have hr : categoricalEquivalences r := categoricalEquivalences.of_postcomp _ _
    (categorical_of_trivial h₀)
    (categorical_of_trivial (comp 0))
  exact categoricalEquivalences.of_precomp _ _ hr
    (categorical_of_trivial (comp 1))

private abbrev intervalPoint : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

private theorem intervalPoint_face (i : Fin 2) :
    stdSimplex.δ i ≫ intervalPoint = leftCylinderEndpoint i.rev (Δ[0] : SSet.{u}) := by
  apply CartesianMonoidalCategory.hom_ext
  · fin_cases i
    · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, Fin.rev]
    · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, Fin.rev]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem intervalLeft_apex {K : SSet.{u}} :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ joinLeft intervalPoint K ≫
      intervalJoinLeft (Δ[0] : SSet.{u}) K =
        lift (𝟙 _) (SSet.const ((LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) := by
  rw [joinLeft, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinLeft, sJoinBif, sJoinStdIso, sJoin, Category.assoc, lift_fst]
    rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _), LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _), LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  · simp only [intervalJoinLeft, sJoinBif, sJoin, Category.assoc, lift_snd]
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, ← Category.assoc, lift_snd, SSet.const_comp]

private theorem intervalRight_base {K : SSet.{u}} :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] ⊗ K) ≫ intervalJoinRight Δ[0] K =
      (Δ[1] : SSet.{u}) ◁ LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinRight, sJoinBif, sJoinStdIso, sJoin, Category.assoc, lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _), LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    have h : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
        stdSimplex.σ (0 : Fin 2) = 𝟙 _ := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [h, Category.comp_id]
  · simp only [intervalJoinRight, sJoinBif, sJoin, Category.assoc, lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd]
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

private theorem intervalLeft_base {K : SSet.{u}} :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[1] : SSet.{u}) K ≫ joinLeft intervalPoint K ≫ intervalJoinLeft Δ[0] K =
      leftCylinderEndpoint 1 K ≫ (Δ[1] : SSet.{u}) ◁ LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K := by
  rw [joinLeft, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Category.id_comp]
  have hw := congrArg (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ ·)
    (intervalJoin_w (Δ[0] : SSet.{u}) K)
  simp only [sJoinBif, ← Category.assoc] at hw
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
    Category.assoc] at hw
  rw [← intervalRight_base]
  exact hw

private theorem sliceEdge_face {K X : SSet.{u}} {p : K ⟶ X}
    (B : LeanFormalizations.Quasicategories.simplicialJoin (Δ[1] : SSet.{u}) K ⟶ X) (hB : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[1] K ≫ B = p)
    (i : Fin 2) :
    stdSimplex.δ i ≫ (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨B, hB⟩ =
      conePoint (joinLeft (stdSimplex.δ i) K ≫ B)
        (by rw [joinLeft, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp, hB]) := by
  apply (simplicialOvercategoryHomEquiv p Δ[0]).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, conePoint_val]
  rfl

private theorem sliceEdge_projection {K X : SSet.{u}} {p : K ⟶ X}
    (B : LeanFormalizations.Quasicategories.simplicialJoin (Δ[1] : SSet.{u}) K ⟶ X) (hB : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[1] K ≫ B = p) :
    (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨B, hB⟩ ≫
      simplicialOvercategoryProjection p = LeanFormalizations.Quasicategories.simplicialJoinInl Δ[1] K ≫ B := by
  rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  rfl


private theorem edge_split_of_final_source {A : SSet.{u}} {a b : A _⦋0⦌}
    (e : Edge a b) (h : SimplicialMap.IsHFinal a) : IsSplitMono (homMk e) := by
  obtain ⟨t⟩ := h.isTerminal_homotopyCategory
  exact ⟨⟨t.from _, t.hom_ext _ _⟩⟩

private theorem edge_split_of_same_simplex {X : SSet.{u}} {x y a b : X _⦋0⦌}
    (e : Edge x y) (e' : Edge a b) (h : e.edge = e'.edge) (hs : IsSplitMono (homMk e)) :
    IsSplitMono (homMk e') := by
  have hx : x = a := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  have hy : y = b := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  subst a b
  have he : e = e' := Edge.ext h
  exact he ▸ hs

private theorem unit_iso_of_split {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X} (η : AdjunctionUnitTransformation L G)
    (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G) (x : X _⦋0⦌)
    (hs : IsSplitMono (homMk (η.component x))) : IsIso (homMk (η.component x)) := by
  let y := (L ≫ G).app (op ⦋0⦌) x
  let := hs
  let r := retraction (homMk (η.component x))
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom r
  change Edge y x at e
  have hn := (SSet.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy e)).trans
    (SSet.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy' η.toSimplicialObjectHomotopy e)).symm
  have hnat : r ≫ homMk (η.component x) =
      homMk (η.component y) ≫ (mapHomotopyCategory (L ≫ G)).map r := by
    rw [← he, mapHomotopyCategory_map_homMk]
    have hE : e.map (𝟙 X) = e := Edge.ext rfl
    rw [hE] at hn
    exact hn
  have hy : IsIso (homMk (η.component y)) :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      (η.component_invStruct_at_right_image hη hG (L.app (op ⦋0⦌) x))
  let M := mapHomotopyCategory L
  have hM : IsIso (M.map (homMk (η.component x))) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 (η.component_map_invStruct hη hG x)
  have hm : M.map (homMk (η.component x)) ≫ M.map r = 𝟙 _ := by
    rw [← M.map_comp]
    exact (congrArg M.map (IsSplitMono.id (homMk (η.component x)))).trans (M.map_id _)
  have hmr : IsIso (M.map (homMk (η.component x)) ≫ M.map r) := hm.symm ▸ inferInstance
  have hr : IsIso (M.map r) := IsIso.of_isIso_comp_left (M.map (homMk (η.component x))) _
  have hR : IsIso ((mapHomotopyCategory (L ≫ G)).map r) := by
    have hF : mapHomotopyCategory (L ≫ G) = M ⋙ mapHomotopyCategory G :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_comp L G)
    rw [hF]
    change IsIso ((mapHomotopyCategory G).map (M.map r))
    infer_instance
  have hcomp : IsIso (r ≫ homMk (η.component x)) := hnat.symm ▸ inferInstance
  have : Epi (homMk (η.component x)) := epi_of_epi r _
  exact isIso_of_epi_of_isSplitMono _

private theorem limit_lift_restriction {A B X : SSet.{u}} [X.Quasicategory]
    (i : A ⟶ B) {p : B ⟶ X} {c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) A ⟶ X}
    (hc : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] A ≫ c = i ≫ p) (hlim : IsLimitDiagram c)
    (hi : trivialKanFibrations (simplicialOvercategoryRestrict i (p := p) rfl)) :
    ∃ C : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) B ⟶ X, LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] B ≫ C = p ∧
      joinRight Δ[0] i ≫ C = c ∧ IsLimitDiagram C := by
  let r := simplicialOvercategoryRestrict i (p := p) rfl
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact hi
  let empty := (⊥ : SSet.Subcomplex (Δ[0] : SSet.{u}))
  let f : (empty : SSet.{u}) ⟶ simplicialOvercategory p :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.2
      naturality := fun _ _ _ ↦ by ext x; exact False.elim x.2 }
  have sq : CommSq f empty.ι r (conePoint c hc) := ⟨by ext n x; exact False.elim x.2⟩
  let := hr empty.ι (MorphismProperty.monomorphisms.infer_property _)
  let C := simplicialOvercategoryHomEquiv p Δ[0] sq.lift
  have hC : joinRight Δ[0] i ≫ C.val = c := by
    have h := simplicialOvercategoryHomEquiv_restrict i rfl sq.lift
    rw [show sq.lift ≫ r = conePoint c hc from sq.fac_right, conePoint_val] at h
    exact h.symm
  exact ⟨C.val, C.property, hC,
    (limit_restrict_iff i C.val C.property (categorical_of_trivial hi)).1 (hC.symm ▸ hlim)⟩

private theorem overcategory_limit_descent {K A X : SSet.{u}} [A.Quasicategory] [X.Quasicategory]
    {f : A ⟶ X} (hf : SimplicialMap.IsCategoricalEquivalence f) (d : K ⟶ A)
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hc : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = d ≫ f)
    (hlim : IsLimitDiagram c) :
    ∃ q : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A, LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ q = d ∧ IsLimitDiagram q := by
  let F := simplicialOvercategoryPostcomp d f
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let : (simplicialOvercategory (d ≫ f)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (mapHomotopyCategory F).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categoricalEquivalences_simplicialOvercategoryPostcomp d f hf.categoricalEquivalences)
  let t := SSet.yonedaEquiv (conePoint c hc)
  obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F)
    (SSet.HomotopyCategory.mk t)
  obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective z
  change SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) x) ≅ SSet.HomotopyCategory.mk t at e
  have hf' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F
    (categoricalEquivalences_simplicialOvercategoryPostcomp d f hf.categoricalEquivalences)
  have hx : SimplicialMap.IsHFinal x :=
    (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hf' x).1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2
        ((isLimitDiagram_iff_point c hc).1 hlim))
  let q := simplicialOvercategoryHomEquiv d Δ[0] (SSet.yonedaEquiv.symm x)
  exact ⟨q.val, q.property, (isLimitDiagram_iff_point q.val q.property).2 (by
    change SimplicialMap.IsHFinal (SSet.yonedaEquiv
      ((simplicialOvercategoryHomEquiv d Δ[0]).symm q))
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact hx)⟩

private theorem descend_cone_in_vertex_image {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {G : Y ⟶ X} (hG : SimplicialMap.IsFullyFaithful G) (d : K ⟶ Y)
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hc : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = d ≫ G)
    (ha : ∃ y : Y _⦋0⦌, G.app (op ⦋0⦌) y = SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K ≫ c))
    (hlim : IsLimitDiagram c) :
    ∃ q : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y, LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ q = d ∧ IsLimitDiagram q := by
  let P : ObjectProperty X.HomotopyCategory :=
    fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (G.app (op ⦋0⦌))
  let I := (fullVertexImage G).ι
  let g := toFullVertexImage G
  have hRange : Subcomplex.range c ≤ fullVertexImage G := by
    apply simplicialJoin_range_le_fullSubcategory P
    · apply range_le_fullSubcategory_of_vertices P
      intro z
      have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
        apply stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [hz, ← SSet.yonedaEquiv_comp, Category.id_comp]
      exact ha
    · apply range_le_fullSubcategory_of_vertices P
      intro z
      change P (SSet.HomotopyCategory.mk
        ((LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c).app (op ⦋0⦌) z))
      rw [hc]
      exact ⟨d.app (op ⦋0⦌) z, rfl⟩
  let q := Subcomplex.lift c hRange
  have hq : q ≫ I = c := Subcomplex.lift_ι _ _
  have hBase : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ q = d ≫ g := by
    apply (cancel_mono I).1
    rw [Category.assoc, Category.assoc, hq, toFullVertexImage_ι]
    exact hc
  have hqLim : IsLimitDiagram q :=
    isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) q (hq.symm ▸ hlim)
  exact overcategory_limit_descent ((isCategoricalEquivalence_toFullVertexImage_iff G).2 hG)
    d q hBase hqLim

private theorem unit_cylinder_endpoint {A X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (c : A ⟶ X) (i : Fin 2) :
    leftCylinderEndpoint i A ≫ ((β_ (Δ[1] : SSet.{u}) A).hom ≫
      (c ▷ (Δ[1] : SSet.{u})) ≫ η.h) =
        if i = 0 then c else c ≫ L ≫ G := by
  have h (i : Fin 2) : leftCylinderEndpoint i A ≫
      (β_ (Δ[1] : SSet.{u}) A).hom ≫ (c ▷ (Δ[1] : SSet.{u})) =
        c ≫ IntervalCorrespondence.intervalFace X i := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint, IntervalCorrespondence.intervalFace, SSet.comp_const]
  rw [reassoc_of% (h i)]
  fin_cases i
  · change c ≫ SSet.ι₀ ≫ η.h = _
    rw [η.h₀, Category.comp_id]
    rfl
  · change c ≫ SSet.ι₁ ≫ η.h = _
    rw [η.h₁]
    rfl

private theorem include_join_apex {K : SSet.{u}} (x : (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K : SSet.{u}) _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫
      (β_ (Δ[1] : SSet.{u}) (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K)).hom =
        IntervalCorrespondence.intervalEdge x := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]

set_option backward.isDefEq.respectTransparency false in
/-- The apex unit of any supplied limiting cone on a diagram in the image of the
right adjoint is an equivalence. -/
private theorem local_cone {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X} (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit)
    (hG : SimplicialMap.IsFullyFaithful G) (d : K ⟶ Y)
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hc : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = d ≫ G)
    (hlim : IsLimitDiagram c) :
    Nonempty (η.component (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K ≫ c))).InvStruct ∧
    ∃ c' : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X,
      LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c' = d ≫ G ∧
      (∃ y : Y _⦋0⦌, G.app (op ⦋0⦌) y = SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K ≫ c')) ∧
      IsLimitDiagram c' := by
  let R := L ≫ G
  let A := LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K
  let x₀ := (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let x := c.app (op ⦋0⦌) x₀
  let V := (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ▷ (Δ[1] : SSet.{u})) ≫ (c ▷ (Δ[1] : SSet.{u})) ≫ η.h
  let U := (β_ (Δ[1] : SSet.{u}) A).hom ≫ (c ▷ (Δ[1] : SSet.{u})) ≫ η.h
  let P := ((Δ[1] : SSet.{u}) ◁ LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K) ≫ U
  have hp : P = (β_ (Δ[1] : SSet.{u}) K).hom ≫ V := by
    dsimp only [P, U, V, A]
    rw [BraidedCategory.braiding_naturality_right_assoc]
  have hv : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder V :=
    (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff V).2 fun k ↦ by
      have he : IntervalCorrespondence.intervalEdge k ≫ V =
          SSet.yonedaEquiv.symm (η.component ((d ≫ G).app (op ⦋0⦌) k)).edge := by
        rw [η.component_yoneda, ← hc]
        have h : IntervalCorrespondence.intervalEdge k ≫ (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ▷ Δ[1]) ≫
            (c ▷ Δ[1]) = IntervalCorrespondence.intervalEdge
              ((LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c).app (op ⦋0⦌) k) := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
        simpa only [V, Category.assoc] using congrArg (· ≫ η.h) h
      obtain ⟨hk⟩ := η.component_invStruct_at_right_image hη hG (d.app (op ⦋0⦌) k)
      apply (isIso_homMk_iff_nonempty_invStruct _).2
      exact ⟨hk.ofEq (by
        change (η.component ((d ≫ G).app (op ⦋0⦌) k)).edge = SSet.yonedaEquiv _
        rw [he, Equiv.apply_symm_apply])⟩
  have hv' : Nonempty (Edge.mk' (SSet.yonedaEquiv (curry V))).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1 hv
  obtain ⟨F, hF⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (curry V)).1 hv'
  let D := uncurry F
  have hD : coherentCylinderIncl K ≫ D = P := by
    rw [hp, coherentCylinderIncl, Category.assoc]
    congr 1
    change K ◁ forward ≫ uncurry F = V
    rw [← uncurry_natural_left, hF, uncurry_curry]
  -- Keep the source apex at time zero while the base varies in the unit cylinder.
  let S : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] ⊗ K) ⟶ X := intervalJoinRight Δ[0] K ≫ U
  have hS : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (Δ[1] ⊗ K) ≫ S = coherentCylinderIncl K ≫ D := by
    dsimp only [S]
    rw [← Category.assoc, intervalRight_base, hD]
  have hS₀ : joinRight Δ[0] (leftCylinderEndpoint 0 K) ≫ S = c := by
    dsimp only [S]
    rw [← Category.assoc, ← leftCylinderEndpoint_zero_simplicialJoin]
    exact unit_cylinder_endpoint η c 0
  have hS_lim : IsLimitDiagram S := (limit_restrict_iff (leftCylinderEndpoint 0 K) S hS
    (categorical_of_trivial (trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _
      (leftAnodyneExtensions_leftCylinderEndpoint_zero K) rfl))).1 (hS₀.symm ▸ hlim)
  have hS₁_lim : IsLimitDiagram (joinRight Δ[0] (leftCylinderEndpoint 1 K) ≫ S) :=
    (limit_restrict_iff (leftCylinderEndpoint 1 K) S hS (interval_restrict_equivalence D)).2 hS_lim
  -- At time one on the base, the entire apex interval is a morphism of cones.
  let B : LeanFormalizations.Quasicategories.simplicialJoin (Δ[1] : SSet.{u}) K ⟶ X := joinLeft intervalPoint K ≫ intervalJoinLeft Δ[0] K ≫ U
  let p := leftCylinderEndpoint 1 K ≫ P
  have hB : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[1] K ≫ B = p := by
    dsimp only [B]
    rw [reassoc_of% (@intervalLeft_base K)]
  have hB₀ : joinLeft (stdSimplex.δ (1 : Fin 2)) K ≫ B =
      joinRight Δ[0] (leftCylinderEndpoint 1 K) ≫ S := by
    dsimp only [B]
    rw [joinLeft, joinLeft, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      intervalPoint_face]
    rw [show (1 : Fin 2).rev = 0 by decide]
    dsimp only [joinRight, S]
    simpa only [sJoinBif, Category.assoc] using
      congrArg (· ≫ U) (intervalJoin_w (Δ[0] : SSet.{u}) K)
  let z := (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨B, hB⟩
  let e := Edge.mk' (SSet.yonedaEquiv z)
  have hFinal : SimplicialMap.IsHFinal ((simplicialOvercategory p).δ (1 : Fin 2) (SSet.yonedaEquiv z)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, sliceEdge_face B hB]
    apply (isLimitDiagram_iff_point _ _).1
    rw [hB₀]
    exact hS₁_lim
  let Q := mapHomotopyCategory (simplicialOvercategoryProjection p)
  have hs' : IsSplitMono (homMk (e.map (simplicialOvercategoryProjection p))) :=
    by
      let := edge_split_of_final_source e hFinal
      change IsSplitMono (Q.map (homMk e))
      infer_instance
  have he : (e.map (simplicialOvercategoryProjection p)).edge = (η.component x).edge := by
    change (simplicialOvercategoryProjection p).app _ (SSet.yonedaEquiv z) = _
    rw [← SSet.yonedaEquiv_comp, sliceEdge_projection]
    dsimp only [B]
    rw [reassoc_of% (@intervalLeft_apex K)]
    dsimp only [U]
    rw [← Category.assoc, include_join_apex]
    have h : IntervalCorrespondence.intervalEdge x₀ ≫ (c ▷ (Δ[1] : SSet.{u})) =
        IntervalCorrespondence.intervalEdge x := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, x, SSet.const_comp]
    rw [← Category.assoc, h, ← η.component_yoneda, Equiv.apply_symm_apply]
  have hx : SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K ≫ c) = x := by
    have h₀ : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans ((Fin.eq_zero _).symm))
    dsimp only [x, x₀]
    rw [← h₀, ← SSet.yonedaEquiv_comp, Category.id_comp, ← SSet.yonedaEquiv_comp]
  have hu : Nonempty (η.component x).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1
      (unit_iso_of_split η hη hG x (edge_split_of_same_simplex _ _ he hs'))
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have heIso : IsIso (homMk e) := by
    exact isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection p) e
      ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨hu.some.ofEq he.symm⟩)
  have htFinal : SimplicialMap.IsHFinal
      ((simplicialOvercategory p).δ (0 : Fin 2) (SSet.yonedaEquiv z)) :=
    (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk e))).1 hFinal
  rw [← stdSimplex.yonedaEquiv_δ_comp, sliceEdge_face B hB] at htFinal
  have hB₁ : joinLeft (stdSimplex.δ (0 : Fin 2)) K ≫ B = c ≫ R := by
    dsimp only [B]
    rw [joinLeft, joinLeft, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      intervalPoint_face]
    change (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) ×ₘ 𝟙 K)) ≫ intervalJoinLeft Δ[0] K ≫ U = _
    rw [← reassoc_of% (leftCylinderEndpoint_one_simplicialJoin (Δ[0] : SSet.{u}) K)]
    exact unit_cylinder_endpoint η c 1
  have hRlim : IsLimitDiagram (c ≫ R) := by
    have h := (isLimitDiagram_iff_point _ _).2 htFinal
    rwa [hB₁] at h
  -- Return to the original base along the coherent interval with the new apex fixed.
  let i₀ := leftCylinderEndpoint 0 K ≫ coherentCylinderIncl K
  let i₁ := leftCylinderEndpoint 1 K ≫ coherentCylinderIncl K
  have hp₁ : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ (c ≫ R) = i₁ ≫ D := by
    rw [← hB₁, joinLeft, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp, hB]
    simp only [i₁, Category.assoc, hD, p]
  obtain ⟨C, hC, hC₁, hClim⟩ := limit_lift_restriction i₁ hp₁ hRlim (coherent_restrict_trivial D 1)
  let c' := joinRight Δ[0] i₀ ≫ C
  have hc'Lim : IsLimitDiagram c' :=
    (limit_restrict_iff i₀ C hC (categorical_of_trivial (coherent_restrict_trivial D 0))).2 hClim
  have hc' : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c' = d ≫ G := by
    dsimp only [c']
    rw [joinRight, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc, hC]
    simp only [i₀, Category.assoc, hD, P]
    rw [reassoc_of% (leftCylinderEndpoint_naturality 0
      (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K))]
    exact (Category.assoc _ _ _).trans
      ((congrArg (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ ·)
        (unit_cylinder_endpoint η c 0)).trans hc)
  have hApex : LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K ≫ c' = LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K ≫ (c ≫ R) := by
    dsimp only [c']
    rw [← hC₁, joinRight, joinRight, ← Category.assoc, ← Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  refine ⟨hx.symm ▸ hu, c', hc', ⟨L.app (op ⦋0⦌) x, ?_⟩, hc'Lim⟩
  rw [hApex, ← Category.assoc, SSet.yonedaEquiv_comp, hx]
  rfl

/-- The actual unit is invertible at the apex of a supplied limit over the original right image. -/
theorem unit_apex_isEquivalence {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X} (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit)
    (hG : SimplicialMap.IsFullyFaithful G) (d : K ⟶ Y)
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hc : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = d ≫ G)
    (hlim : IsLimitDiagram c) :
    Nonempty (η.component (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K ≫ c))).InvStruct :=
  (local_cone η hη hG d c hc hlim).1

/-- A supplied limit on the right image produces a limiting cone over the original diagram. -/
theorem exists_target_limit_of_supplied {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) (d : K ⟶ Y)
    (c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) (hc : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = d ≫ G)
    (hlim : IsLimitDiagram c) :
    ∃ q : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
      LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hAdj
  obtain ⟨_, c', hc', hApex, hc'Lim⟩ := local_cone η hη hG d c hc hlim
  exact descend_cone_in_vertex_image hG d c' hc' hApex hc'Lim

/-- A reflective localization inherits limits of any shape admitted by the source. -/
theorem exists_target_limit {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    (hX : ∀ b : K ⟶ X, ∃ c : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X,
      LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = b ∧ IsLimitDiagram c) (d : K ⟶ Y) :
    ∃ q : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
      LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨c, hc, hlim⟩ := hX (d ≫ G)
  exact exists_target_limit_of_supplied hAdj hG d c hc hlim

end
end ReflectiveTargetLimits
end HigherToposTheory
