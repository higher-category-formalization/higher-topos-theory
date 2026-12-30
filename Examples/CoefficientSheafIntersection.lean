module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter7.CoefficientSheafIntersection

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.StrictSheafMayerVietoris

/-!
# Moving controls and witnesses for `CoefficientSheafIntersection` (Hub `#4072`)

On the discrete two-point topological space `TwoPoints = ULift.{1} Bool` with discrete space values
in `spaces.{0}`:
1. **Good discrete-space sheaf with fibers of sizes `2` and `3` and `6` global sections
   (`twoThreeSheaf`, `isSheaf_twoThreeDiagram`, `card_twoThreeSheaf_sections`)**:
   - `twoThreeSheaf` has fiber `Fin 2` (size `2`) over `{⟨false⟩}`, fiber `Fin 3` (size `3`) over
     `{⟨true⟩}`, terminal fiber `PUnit` (size `1`) over `⊥`, and `Fin 2 × Fin 3` (`6` global
     sections) over `⊤`, and satisfies `IsSheaf`.
2. **Invertible-transition full subcategory `C ⊆ Fun(Δ[1], E)` (`invertibleTransitions`,
   `preservesCoveringSieveLimits_invertibleTransitions_ι`)**:
   - For any quasicategory `E`, the literal full subcategory of `(ihom Δ[1]).obj E` spanned by
     edges whose homotopy-category morphism is invertible is categorically equivalent to `E` via
     constant diagrams and vertex-`0` evaluation, and its inclusion preserves all covering-sieve
     limit cones.
3. **Constant-in-`D` non-sheaf inside the coefficient subcategory
   (`badConstDiagram_mem_range_not_sheaf`)**:
   - `badTwoGlobalDiagram` (`PLift (V = ⊤) → Bool`) is terminal (`1` point) on all proper opens
     `{⟨false⟩}`, `{⟨true⟩}`, `⊥` yet has `2` global sections (`Bool`) on `⊤`, so it fails
     `IsSheaf`; its constant `Δ[1]`-diagram belongs to `Subcomplex.range ((ihom U).map C.ι)` yet
     does **not** belong to `sheavesOfSpace TwoPoints A` or the intersection.
4. **Varying-in-`Δ[1]` sheaf outside the coefficient subcategory
   (`nonInvertibleSheaf_mem_sheaves_not_range`)**:
   - The sheaf of `Δ[1]`-diagrams whose value over `{⟨false⟩}` is the non-equivalence `1 → Bool`
     belongs to `sheavesOfSpace TwoPoints ((ihom Δ[1]).obj spaces.{0})` and transports across
     `sheafCurryingIso`, yet does **not** belong to `Subcomplex.range ((ihom U).map C.ι)`.
5. **Single-parameter evaluation insufficient + `presheaves D₀` specialization
   (`single_parameter_insufficient`, `presheafCurryingOnTwoPoints`,
   `isQuasicategoryLeftAdjoint_fin2FinalPresheafReflector`,
   `fullSubcategory_hFinal_fin2Presheaves_ne_bot_and_ne_top`,
   `reflectivePresheafIntersectionOnTwoPoints`, `reflectivePresheafSheavesIsoOnTwoPoints`,
   `reflectivePresheafSheafCriterionOnTwoPoints`)**:
   - The natural transformation `badToTerminalDiagram` (from `badTwoGlobalDiagram` at vertex `0` to
     the terminal sheaf at vertex `1`) has a sheaf at parameter vertex `1` and a non-sheaf at
     parameter vertex `0`, hence is not a sheaf.
   - Instantiates `presheafNerveSheafCurryingIso` and constructs a nonempty (`≠ ⊥`) and genuinely
     proper (`≠ ⊤`) full reflective subcategory of `presheaves (nerve (ULift.{0} (Fin 2)))` via
     `isReflectiveSubcategory_hFinal_of_exists_isHFinal` to instantiate
     `range_reflectivePresheafSheaves_eq_inf`, `reflectivePresheafSheavesIsoIntersection`, and
     `isSheaf_reflectivePresheafSubcategory_iff`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.CoefficientSheafIntersection
open HigherToposTheory.SliceClassification (areHomotopic_of_homotopy homEdge homEdge_yoneda
  isIso_homMk_of_fullSubcategory_ι)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal)
open LeanFormalizations.Quasicategories.PointwiseIsomorphisms (isIso_homMk_iff)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace CoefficientSheafIntersectionExample

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. The discrete two-point space and discrete-space product sheaves -/

/-- The discrete two-point space in `Type 1` (matching `spaces.{0} : SSet.{1}`). -/
abbrev TwoPoints : Type 1 := ULift.{1} Bool

/-- Singleton open `{⟨b⟩}` of `TwoPoints`. -/
def pointOpen (b : Bool) : Opens TwoPoints := ⟨{⟨b⟩}, isOpen_discrete _⟩

private abbrev boolOpensIso : Opens TwoPoints ≃o Opens Bool :=
  (Homeomorph.ulift.{1, 0} (X := Bool)).opensCongr

/-- Product-over-points presheaf of types `(false ∈ V → A₀) × (true ∈ V → A₁)` on `Opens Bool`. -/
def prodTypePresheaf (A₀ A₁ : Type 0) : (Opens Bool)ᵒᵖ ⥤ Type 0 where
  obj V := (PLift (false ∈ V.unop) → A₀) × (PLift (true ∈ V.unop) → A₁)
  map f := ↾fun s ↦
    (fun h ↦ s.1 ⟨leOfHom f.unop h.down⟩, fun h ↦ s.2 ⟨leOfHom f.unop h.down⟩)

/-- Product-over-points strict simplicial presheaf of discrete Kan complexes on `Opens Bool`. -/
def prodConstPresheaf (A₀ A₁ : Type 0) : (Opens Bool)ᵒᵖ ⥤ SSet.{0} :=
  prodTypePresheaf A₀ A₁ ⋙ SimplicialObject.const (Type 0)

private theorem prodConstPresheaf_kan (A₀ A₁ : Type 0) (V : (Opens Bool)ᵒᵖ) :
    ((prodConstPresheaf A₀ A₁).obj V).KanComplex :=
  kanComplex_const _

/-- The `spaces.{0}`-valued diagram on `TwoPoints` associated to `prodConstPresheaf A₀ A₁`. -/
def prodSpacesDiagram (A₀ A₁ : Type 0) : nerve (Opens TwoPoints)ᵒᵖ ⟶ spaces.{0} :=
  strictPresheafDiagramOfSpace (prodConstPresheaf A₀ A₁) (prodConstPresheaf_kan A₀ A₁)

private theorem fibration_const_of_unique {α β : Type 0} (hβ : Unique β) (φ : α → β) :
    Fibration ((SimplicialObject.const (Type 0)).map (↾φ)) := by
  let C : Type 0 ⥤ SSet.{0} := SimplicialObject.const (Type 0)
  let : Unique β := hβ
  let : (C.obj α).KanComplex := kanComplex_const α
  have hT : IsTerminal (C.obj β) :=
    Functor.isTerminalConst _ ((Limits.Types.isTerminalEquivUnique β).symm hβ)
  let : IsIso (terminal.from (C.obj β)) :=
    isIso_of_isTerminal hT terminalIsTerminal (terminal.from (C.obj β))
  rw [show C.map (↾φ) = terminal.from (C.obj α) ≫ inv (terminal.from (C.obj β)) by
    rw [IsIso.eq_comp_inv]; exact terminal.hom_ext _ _]
  infer_instance

private theorem isPullback_const_type {P A B S : Type 0}
    (fstf : P → A) (sndf : P → B) (ff : A → S) (gf : B → S)
    (hcomm : ∀ p, ff (fstf p) = gf (sndf p))
    (hbij : Function.Bijective (fun p : P ↦ (fstf p, sndf p))) :
    IsPullback
      ((SimplicialObject.const (Type 0)).map (↾fstf))
      ((SimplicialObject.const (Type 0)).map (↾sndf))
      ((SimplicialObject.const (Type 0)).map (↾ff))
      ((SimplicialObject.const (Type 0)).map (↾gf)) := by
  let C := SimplicialObject.const (Type 0)
  have hw : C.map (↾fstf) ≫ C.map (↾ff) = C.map (↾sndf) ≫ C.map (↾gf) := by
    rw [← C.map_comp, ← C.map_comp]
    congr 1
    ext p
    exact hcomm p
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦
      { app := fun d ↦ ↾fun z ↦ (Equiv.ofBijective _ hbij).symm
          (s.fst.app d z, s.snd.app d z)
        naturality := fun d₁ d₂ θ ↦ by
          apply ConcreteCategory.hom_ext
          intro z
          apply (Equiv.ofBijective _ hbij).injective
          change (Equiv.ofBijective _ hbij) ((Equiv.ofBijective _ hbij).symm
              (s.fst.app d₂ (s.pt.map θ z), s.snd.app d₂ (s.pt.map θ z))) =
            (Equiv.ofBijective _ hbij) ((Equiv.ofBijective _ hbij).symm
              (s.fst.app d₁ z, s.snd.app d₁ z))
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact Prod.ext (s.fst.naturality_apply θ z) (s.snd.naturality_apply θ z) })
    (fun s ↦ by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      exact congrArg Prod.fst ((Equiv.ofBijective _ hbij).apply_symm_apply
        (s.fst.app d z, s.snd.app d z)))
    (fun s ↦ by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      exact congrArg Prod.snd ((Equiv.ofBijective _ hbij).apply_symm_apply
        (s.fst.app d z, s.snd.app d z)))
    (fun s m hm₁ hm₂ ↦ by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      apply (Equiv.ofBijective _ hbij).injective
      change (Equiv.ofBijective _ hbij) (m.app d z) =
        (Equiv.ofBijective _ hbij) ((Equiv.ofBijective _ hbij).symm
          (s.fst.app d z, s.snd.app d z))
      rw [Equiv.apply_symm_apply]
      have h1 : fstf (m.app d z) = s.fst.app d z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ d) z
      have h2 : sndf (m.app d z) = s.snd.app d z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ d) z
      exact Prod.ext h1 h2))

/-- General sheaf criterion for a discrete-type presheaf `F : (Opens Bool)ᵒᵖ ⥤ Type 0`. -/
private theorem isSheaf_of_typePresheaf_bool (F : (Opens Bool)ᵒᵖ ⥤ Type 0)
    (hBot : Unique (F.obj (op (boolOpensIso ⊥))))
    (hInter : Unique (F.obj (op (boolOpensIso (pointOpen false ⊓ pointOpen true)))))
    (hPair : Function.Bijective (fun s : F.obj (op (boolOpensIso (pointOpen false ⊔ pointOpen true))) ↦
      (F.map (homOfLE (boolOpensIso.monotone
          (le_sup_left : pointOpen false ≤ pointOpen false ⊔ pointOpen true))).op s,
       F.map (homOfLE (boolOpensIso.monotone
          (le_sup_right : pointOpen true ≤ pointOpen false ⊔ pointOpen true))).op s))) :
    IsSheaf (strictPresheafDiagramOfSpace (F ⋙ SimplicialObject.const (Type 0))
      (fun _ ↦ kanComplex_const _)) := by
  let G : (Opens Bool)ᵒᵖ ⥤ SSet.{0} := F ⋙ SimplicialObject.const (Type 0)
  have hG : ∀ V, (G.obj V).KanComplex := fun _ ↦ kanComplex_const _
  intro U S hS
  by_cases hUS : U ∈ S
  · exact isLimitDiagram_posetCone_of_prop _ hUS
  by_cases hf : (⟨false⟩ : TwoPoints) ∈ U
  · by_cases ht : (⟨true⟩ : TwoPoints) ∈ U
    · have hUtop : U = ⊤ := by
        ext ⟨b⟩; cases b
        · exact iff_of_true hf trivial
        · exact iff_of_true ht trivial
      subst hUtop
      have hPf : pointOpen false ∈ S := by
        obtain ⟨V, hVS, hVf⟩ := Set.mem_iUnion₂.1
          (hS.2.2 (show (⟨false⟩ : TwoPoints) ∈ (⊤ : Opens TwoPoints) from trivial))
        exact hS.1 (fun ⟨b⟩ hb ↦ by
          obtain rfl : b = false := ULift.up.inj (Set.mem_singleton_iff.1 hb); exact hVf) hVS
      have hPt : pointOpen true ∈ S := by
        obtain ⟨V, hVS, hVt⟩ := Set.mem_iUnion₂.1
          (hS.2.2 (show (⟨true⟩ : TwoPoints) ∈ (⊤ : Opens TwoPoints) from trivial))
        exact hS.1 (fun ⟨b⟩ hb ↦ by
          obtain rfl : b = true := ULift.up.inj (Set.mem_singleton_iff.1 hb); exact hVt) hVS
      have hSup : pointOpen false ⊔ pointOpen true = ⊤ := by
        ext ⟨b⟩; cases b <;> simp [pointOpen]
      have hSUnion : ∀ W : Opens TwoPoints, W ≤ pointOpen false ⊔ pointOpen true →
          (W ∈ S ↔ W ≤ pointOpen false ∨ W ≤ pointOpen true) := by
        intro W _
        refine ⟨fun hWS ↦ ?_,
          fun hOr ↦ hOr.elim (fun hle ↦ hS.1 hle hPf) (fun hle ↦ hS.1 hle hPt)⟩
        by_cases hWf : (⟨false⟩ : TwoPoints) ∈ W
        · by_cases hWt : (⟨true⟩ : TwoPoints) ∈ W
          · exfalso
            apply hUS
            have hWtop : W = ⊤ := by
              ext ⟨b⟩; cases b
              · exact iff_of_true hWf trivial
              · exact iff_of_true hWt trivial
            exact hWtop ▸ hWS
          · exact Or.inl fun ⟨b⟩ hb ↦ by
              cases b
              · exact rfl
              · exact (hWt hb).elim
        · exact Or.inr fun ⟨b⟩ hb ↦ by
            cases b
            · exact (hWf hb).elim
            · exact rfl
      rw [← hSup]
      refine (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ S) _
        (le_sup_left : pointOpen false ≤ pointOpen false ⊔ pointOpen true)
        le_sup_right inf_le_left inf_le_right
        (fun _ h₁ h₂ ↦ le_inf h₁ h₂) hSUnion).2 ?_
      refine (isPullbackSquare_posetSquare_iff_isHomotopyCartesian boolOpensIso G hG
        le_sup_left le_sup_right inf_le_left inf_le_right).2 ?_
      have : Fibration (G.map (homOfLE (boolOpensIso.monotone
          (inf_le_left : pointOpen false ⊓ pointOpen true ≤ pointOpen false))).op) :=
        fibration_const_of_unique hInter _
      apply isHomotopyCartesian_of_isPullback
      exact isPullback_const_type _ _ _ _ (fun _ ↦ (hInter.uniq _).trans (hInter.uniq _).symm) hPair
    · exfalso
      obtain ⟨V, hVS, hVf⟩ := Set.mem_iUnion₂.1 (hS.2.2 hf)
      have hVU : V = U := le_antisymm (hS.2.1 V hVS) fun ⟨b⟩ hb ↦ by
        cases b
        · exact hVf
        · exact (ht hb).elim
      exact hUS (hVU ▸ hVS)
  · by_cases ht : (⟨true⟩ : TwoPoints) ∈ U
    · exfalso
      obtain ⟨V, hVS, hVt⟩ := Set.mem_iUnion₂.1 (hS.2.2 ht)
      have hVU : V = U := le_antisymm (hS.2.1 V hVS) fun ⟨b⟩ hb ↦ by
        cases b
        · exact (hf hb).elim
        · exact hVt
      exact hUS (hVU ▸ hVS)
    · have hUbot : U = ⊥ := by
        ext ⟨b⟩; cases b
        · exact iff_of_false hf False.elim
        · exact iff_of_false ht False.elim
      subst hUbot
      have hSempty : S = ∅ := Set.eq_empty_of_forall_notMem fun V hVS ↦
        hUS (le_bot_iff.1 (hS.2.1 V hVS) ▸ hVS)
      subst hSempty
      have : IsEmpty (posetSubBelow (· ∈ (∅ : Set (Opens TwoPoints))) ⊥) := ⟨fun x ↦ x.2.2⟩
      refine (isFinal_iff_isLimitDiagram_posetCone_empty _ _ ⊥).1 ?_
      rw [strictPresheafDiagramOfSpace, strictPresheafDiagram_vertex]
      let : Unique (F.obj (op (boolOpensIso ⊥))) := hBot
      exact isFinal_ofKan_discreteKan (F.obj (op (boolOpensIso ⊥)))

/-- Every `prodSpacesDiagram A₀ A₁` on `TwoPoints` satisfies `IsSheaf`. -/
theorem isSheaf_prodSpacesDiagram (A₀ A₁ : Type 0) :
    IsSheaf (prodSpacesDiagram A₀ A₁) := by
  have hfUf : false ∈ boolOpensIso (pointOpen false) :=
    show (⟨false⟩ : TwoPoints) ∈ pointOpen false from rfl
  have hntUf : true ∉ boolOpensIso (pointOpen false) := fun h ↦
    Bool.noConfusion (ULift.up.inj (Set.mem_singleton_iff.1 h))
  have hnfUt : false ∉ boolOpensIso (pointOpen true) := fun h ↦
    Bool.noConfusion (ULift.up.inj (Set.mem_singleton_iff.1 h))
  have htUt : true ∈ boolOpensIso (pointOpen true) :=
    show (⟨true⟩ : TwoPoints) ∈ pointOpen true from rfl
  refine isSheaf_of_typePresheaf_bool (prodTypePresheaf A₀ A₁)
    { default := (fun h ↦ h.down.elim, fun h ↦ h.down.elim)
      uniq := fun ⟨_, _⟩ ↦ Prod.ext (funext fun h ↦ h.down.elim) (funext fun h ↦ h.down.elim) }
    { default := (fun h ↦ (hnfUt h.down.2).elim, fun h ↦ (hntUf h.down.1).elim)
      uniq := fun ⟨_, _⟩ ↦ Prod.ext (funext fun h ↦ (hnfUt h.down.2).elim)
        (funext fun h ↦ (hntUf h.down.1).elim) }
    ⟨fun p₁ p₂ hp ↦ Prod.ext
      (funext fun ⟨_⟩ ↦ congrFun (congrArg Prod.fst (congrArg Prod.fst hp)) ⟨hfUf⟩)
      (funext fun ⟨_⟩ ↦ congrFun (congrArg Prod.snd (congrArg Prod.snd hp)) ⟨htUt⟩),
     fun ⟨a, b⟩ ↦ ⟨(fun _ ↦ a.1 ⟨hfUf⟩, fun _ ↦ b.2 ⟨htUt⟩),
      Prod.ext
        (Prod.ext (funext fun _ ↦ rfl) (funext fun h ↦ (hntUf h.down).elim))
        (Prod.ext (funext fun h ↦ (hnfUt h.down).elim) (funext fun _ ↦ rfl))⟩⟩

/-- Good discrete-space sheaf on `TwoPoints` with fibers of sizes `2` (`Fin 2`) and `3` (`Fin 3`)
and `6` global sections. -/
def twoThreeDiagram : nerve (Opens TwoPoints)ᵒᵖ ⟶ spaces.{0} :=
  prodSpacesDiagram (Fin 2) (Fin 3)

theorem isSheaf_twoThreeDiagram : IsSheaf twoThreeDiagram :=
  isSheaf_prodSpacesDiagram (Fin 2) (Fin 3)

def twoThreeSheaf : (sheavesOfSpace TwoPoints spaces.{0} : SSet.{1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ twoThreeDiagram,
    (mem_sheavesOfSpace_vertex _).2 isSheaf_twoThreeDiagram⟩

private def funEmptyEquivPUnit {α β : Type 0} (h : IsEmpty α) : (α → β) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := h.elim
  left_inv _ := funext h.elim
  right_inv _ := rfl

/-- Section vertex type `(spaces.vertexEquiv (twoThreeSheaf(V))).obj _⦋0⦌` over `{⟨false⟩}`,
`{⟨true⟩}`, and `⊤` has respective cardinalities `2`, `3`, and `6` (via explicit equivalences with
`Fin 2`, `Fin 3`, and `Fin 2 × Fin 3`). -/
def twoThreeFalseEquiv :
    (spaces.vertexEquiv ((sheafEvaluation spaces.{0} (pointOpen false)).app (op ⦋0⦌)
      twoThreeSheaf)).obj _⦋0⦌ ≃ Fin 2 := by
  rw [sheafEvaluation_app_vertex, twoThreeSheaf, Equiv.symm_apply_apply, twoThreeDiagram,
    prodSpacesDiagram, strictPresheafDiagramOfSpace, strictPresheafDiagram_vertex,
    spaces.vertexEquiv_ofKan]
  change ((PLift (false ∈ boolOpensIso (pointOpen false)) → Fin 2) ×
    (PLift (true ∈ boolOpensIso (pointOpen false)) → Fin 3)) ≃ Fin 2
  have hf : false ∈ boolOpensIso (pointOpen false) :=
    show (⟨false⟩ : TwoPoints) ∈ pointOpen false from rfl
  have hnt : IsEmpty (PLift (true ∈ boolOpensIso (pointOpen false))) :=
    ⟨fun h ↦ Bool.noConfusion (ULift.up.inj (Set.mem_singleton_iff.1 h.down))⟩
  let : Unique (PLift (false ∈ boolOpensIso (pointOpen false))) :=
    ⟨⟨⟨hf⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact (Equiv.prodCongr (Equiv.funUnique _ _) (funEmptyEquivPUnit hnt)).trans
    { toFun := Prod.fst, invFun := fun a ↦ (a, PUnit.unit),
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl }

def twoThreeTrueEquiv :
    (spaces.vertexEquiv ((sheafEvaluation spaces.{0} (pointOpen true)).app (op ⦋0⦌)
      twoThreeSheaf)).obj _⦋0⦌ ≃ Fin 3 := by
  rw [sheafEvaluation_app_vertex, twoThreeSheaf, Equiv.symm_apply_apply, twoThreeDiagram,
    prodSpacesDiagram, strictPresheafDiagramOfSpace, strictPresheafDiagram_vertex,
    spaces.vertexEquiv_ofKan]
  change ((PLift (false ∈ boolOpensIso (pointOpen true)) → Fin 2) ×
    (PLift (true ∈ boolOpensIso (pointOpen true)) → Fin 3)) ≃ Fin 3
  have hnf : IsEmpty (PLift (false ∈ boolOpensIso (pointOpen true))) :=
    ⟨fun h ↦ Bool.noConfusion (ULift.up.inj (Set.mem_singleton_iff.1 h.down))⟩
  have ht : true ∈ boolOpensIso (pointOpen true) :=
    show (⟨true⟩ : TwoPoints) ∈ pointOpen true from rfl
  let : Unique (PLift (true ∈ boolOpensIso (pointOpen true))) :=
    ⟨⟨⟨ht⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact (Equiv.prodCongr (funEmptyEquivPUnit hnf) (Equiv.funUnique _ _)).trans
    { toFun := Prod.snd, invFun := fun b ↦ (PUnit.unit, b),
      left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl, right_inv := fun _ ↦ rfl }

def twoThreeGlobalEquiv :
    (spaces.vertexEquiv ((sheafEvaluation spaces.{0} ⊤).app (op ⦋0⦌)
      twoThreeSheaf)).obj _⦋0⦌ ≃ Fin 2 × Fin 3 := by
  rw [sheafEvaluation_app_vertex, twoThreeSheaf, Equiv.symm_apply_apply, twoThreeDiagram,
    prodSpacesDiagram, strictPresheafDiagramOfSpace, strictPresheafDiagram_vertex,
    spaces.vertexEquiv_ofKan]
  change ((PLift (false ∈ boolOpensIso ⊤) → Fin 2) ×
    (PLift (true ∈ boolOpensIso ⊤) → Fin 3)) ≃ Fin 2 × Fin 3
  let : Unique (PLift (false ∈ boolOpensIso ⊤)) := ⟨⟨⟨trivial⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let : Unique (PLift (true ∈ boolOpensIso ⊤)) := ⟨⟨⟨trivial⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact Equiv.prodCongr (Equiv.funUnique _ _) (Equiv.funUnique _ _)

theorem card_twoThreeSheaf_sections :
    Fintype.card (Fin 2) = 2 ∧ Fintype.card (Fin 3) = 3 ∧ Fintype.card (Fin 2 × Fin 3) = 6 := by
  simp

/-! ### 2. Invertible-transition full subcategory `C ⊆ Fun(Δ[1], E)` -/

/-- The two vertices `0` and `1` of `Δ[1] : SSet.{1}`. -/
abbrev v₀ : (Δ[1] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
abbrev v₁ : (Δ[1] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1

/-- Constant `D`-diagram functor `E ⟶ (ihom D).obj E`. -/
def constDiagram (D E : SSet.{1}) : E ⟶ (ihom D).obj E :=
  curry (snd D E)

@[reassoc (attr := simp)]
theorem constDiagram_evalAtVertex (D E : SSet.{1}) (d : D _⦋0⦌) :
    constDiagram D E ≫ evalAtVertex d E = 𝟙 E := by
  dsimp only [constDiagram]
  rw [comp_evalAtVertex, uncurry_curry, lift_snd]

theorem constDiagram_app_zero (D E : SSet.{1}) (y : E _⦋0⦌) :
    (constDiagram D E).app (op ⦋0⦌) y = functionSpaceVertexEquiv D E (SSet.const y) := by
  have h : SSet.yonedaEquiv.symm ((constDiagram D E).app (op ⦋0⦌) y) =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv D E (SSet.const y)) := by
    apply uncurry_injective
    have hy : SSet.yonedaEquiv.symm ((constDiagram D E).app (op ⦋0⦌) y) =
        SSet.yonedaEquiv.symm y ≫ curry (snd D E) := by
      dsimp only [constDiagram]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hy, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
    have hpt := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
      (SSet.const y : D ⟶ E) (Δ[0] : SSet.{1})
    rw [show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hpt
    have hyConst : SSet.yonedaEquiv.symm y = SSet.const y := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    rw [hpt, hyConst, SSet.comp_const, SSet.comp_const]
  exact SSet.yonedaEquiv.symm.injective h

/-- Object predicate on `(ihom (Δ[1] : SSet.{1})).obj E` selecting edges `Δ[1] ⟶ E` whose
homotopy-category morphism is an isomorphism in `E.HomotopyCategory`. -/
def invertibleTransitionObjects (E : SSet.{1}) :
    ObjectProperty ((ihom (Δ[1] : SSet.{1})).obj E).HomotopyCategory :=
  fun x ↦ IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv
    ((functionSpaceVertexEquiv (Δ[1] : SSet.{1}) E).symm (SSet.HomotopyCategory.objEquiv x)))))

/-- The literal full subcategory `C ⊆ Fun(Δ[1], E)` of diagrams with invertible transition. -/
abbrev invertibleTransitions (E : SSet.{1}) :
    ((ihom (Δ[1] : SSet.{1})).obj E).Subcomplex :=
  fullSubcategory ((ihom (Δ[1] : SSet.{1})).obj E) (invertibleTransitionObjects E)

@[simp]
theorem mem_invertibleTransitions_vertex {E : SSet.{1}} (e : (Δ[1] : SSet.{1}) ⟶ E) :
    functionSpaceVertexEquiv (Δ[1] : SSet.{1}) E e ∈ (invertibleTransitions E).obj (op ⦋0⦌) ↔
      IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv e))) := by
  rw [mem_fullSubcategory_obj_zero]
  change IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv
    ((functionSpaceVertexEquiv (Δ[1] : SSet.{1}) E).symm
      (functionSpaceVertexEquiv (Δ[1] : SSet.{1}) E e))))) ↔ _
  rw [Equiv.symm_apply_apply]

private theorem isIso_homMk_of_edge_eq {E : SSet.{1}} {a b a' b' : E _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge a' b'} (h : e₁.edge = e₂.edge) :
    IsIso (homMk e₁) ↔ IsIso (homMk e₂) := by
  have ha : a = a' := e₁.src_eq.symm.trans ((congrArg (E.δ 1) h).trans e₂.src_eq)
  have hb : b = b' := e₁.tgt_eq.symm.trans ((congrArg (E.δ 0) h).trans e₂.tgt_eq)
  subst ha; subst hb
  rw [SSet.Edge.ext h]

private theorem isIso_homMk_const_edge {E : SSet.{1}} (y : E _⦋0⦌) :
    IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{1}) ⟶ E)))) := by
  have hEq : (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{1}) ⟶ E))).edge =
      (SSet.Edge.id y).edge := by
    have hconst : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 : ⦋1⦌ ⟶ ⦋0⦌) = SimplexCategory.σ 0 := by
      ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = E.map (SimplexCategory.σ 0).op y
    rw [hconst]
  rw [isIso_homMk_of_edge_eq hEq, SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- Constant-diagram inclusion `E ⟶ invertibleTransitions E`. -/
def constToInvertible (E : SSet.{1}) : E ⟶ (invertibleTransitions E : SSet.{1}) :=
  Subcomplex.lift (constDiagram (Δ[1] : SSet.{1}) E) (by
    apply range_le_fullSubcategory_of_vertices
    intro y
    rw [constDiagram_app_zero]
    exact (mem_fullSubcategory_obj_zero (invertibleTransitionObjects E) _).1
      ((mem_invertibleTransitions_vertex (SSet.const y)).2 (isIso_homMk_const_edge y)))

/-- Simplicial minimum map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(a, b) ↦ min a b`. -/
private def minDeltaOne : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun p ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ min ((SSet.stdSimplex.objEquiv p.1).toOrderHom k)
        ((SSet.stdSimplex.objEquiv p.2).toOrderHom k),
     fun _ _ h ↦ min_le_min ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro _
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext _
    rfl

private theorem minDeltaOne_right_zero :
    lift (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1})) (SSet.const v₀) ≫ minDeltaOne =
      SSet.const v₀ := by
  apply SSet.hom_ext; rintro ⟨m⟩; apply ConcreteCategory.hom_ext; intro p
  apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext k
  change min (((SSet.stdSimplex.objEquiv p.1).toOrderHom k).val) 0 = 0
  exact Nat.min_eq_right (Nat.zero_le _)

private theorem minDeltaOne_right_one :
    lift (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1})) (SSet.const v₁) ≫ minDeltaOne =
      fst _ _ := by
  apply SSet.hom_ext; rintro ⟨m⟩; apply ConcreteCategory.hom_ext; intro p
  apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext k
  have hk : ((SSet.stdSimplex.objEquiv p.1).toOrderHom k).val ≤ 1 :=
    Nat.lt_succ_iff.1 ((SSet.stdSimplex.objEquiv p.1).toOrderHom k).isLt
  change min (((SSet.stdSimplex.objEquiv p.1).toOrderHom k).val) 1 =
    ((SSet.stdSimplex.objEquiv p.1).toOrderHom k).val
  exact Nat.min_eq_left hk

private theorem minDeltaOne_left_zero :
    lift (SSet.const v₀) (𝟙 (Δ[1] : SSet.{1})) ≫ minDeltaOne = SSet.const v₀ := by
  apply SSet.hom_ext; rintro ⟨m⟩; apply ConcreteCategory.hom_ext; intro p
  apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext k
  change min 0 (((SSet.stdSimplex.objEquiv p).toOrderHom k).val) = 0
  exact Nat.min_eq_left (Nat.zero_le _)

private theorem minDeltaOne_left_one :
    lift (SSet.const v₁) (𝟙 (Δ[1] : SSet.{1})) ≫ minDeltaOne = 𝟙 (Δ[1] : SSet.{1}) := by
  apply SSet.hom_ext; rintro ⟨m⟩; apply ConcreteCategory.hom_ext; intro p
  apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext k
  have hk : ((SSet.stdSimplex.objEquiv p).toOrderHom k).val ≤ 1 :=
    Nat.lt_succ_iff.1 ((SSet.stdSimplex.objEquiv p).toOrderHom k).isLt
  change min 1 (((SSet.stdSimplex.objEquiv p).toOrderHom k).val) =
    ((SSet.stdSimplex.objEquiv p).toOrderHom k).val
  exact Nat.min_eq_right hk

/-- For every quasicategory `E` and space `X`, the literal full subcategory inclusion
`(invertibleTransitions E).ι : invertibleTransitions E ⟶ (ihom Δ[1]).obj E` preserves all
covering-sieve limit cones over `X`. -/
theorem preservesCoveringSieveLimits_invertibleTransitions_ι (X : Type 1) [TopologicalSpace X]
    (E : SSet.{1}) [E.Quasicategory] :
    PreservesCoveringSieveLimits X (invertibleTransitions E).ι := by
  let D : SSet.{1} := Δ[1]
  let A : SSet.{1} := (ihom D).obj E
  let C : SSet.{1} := (invertibleTransitions E : SSet.{1})
  let i : C ⟶ A := (invertibleTransitions E).ι
  let : A.Quasicategory := functorSimplicialSet_quasicategory D E
  let : C.Quasicategory := fullSubcategory_quasicategory (invertibleTransitionObjects E)
  let ev₀C : C ⟶ E := i ≫ evalAtVertex v₀ E
  let cToC : E ⟶ C := constToInvertible E
  have hRetr : cToC ≫ ev₀C = 𝟙 E := by
    dsimp only [cToC, ev₀C, i, constToInvertible]
    rw [← Category.assoc, Subcomplex.lift_ι, constDiagram_evalAtVertex]
  let cylA : A ⊗ D ⟶ A :=
    curry (lift (lift (fst D (A ⊗ D)) (snd D (A ⊗ D) ≫ snd A D) ≫ minDeltaOne)
      (snd D (A ⊗ D) ≫ fst A D) ≫ (ihom.ev D).app E)
  have hCyl₀ : SSet.ι₀ ≫ cylA = evalAtVertex v₀ E ≫ constDiagram D E := by
    apply uncurry_injective
    dsimp only [cylA, constDiagram]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
    have hL : (D ◁ (SSet.ι₀ : A ⟶ A ⊗ D)) ≫
        lift (lift (fst D (A ⊗ D)) (snd D (A ⊗ D) ≫ snd A D) ≫ minDeltaOne)
          (snd D (A ⊗ D) ≫ fst A D) =
        snd D A ≫ lift (SSet.const v₀) (𝟙 A) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← Category.assoc]
        have hMid : (D ◁ (SSet.ι₀ : A ⟶ A ⊗ D)) ≫
            lift (fst D (A ⊗ D)) (snd D (A ⊗ D) ≫ snd A D) =
            (𝟙 D ⊗ₘ SSet.stdSimplex.isTerminalObj₀.from A) ≫
              lift (fst D (Δ[0] : SSet.{1})) (SSet.const v₀) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, whiskerLeft_fst, Category.assoc, lift_fst,
              tensorHom_fst, Category.comp_id]
          · rw [Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_snd, Category.assoc,
              SSet.ι₀_snd, SSet.comp_const, Category.assoc, lift_snd, SSet.comp_const]
        rw [hMid, Category.assoc, minDeltaOne_right_zero, SSet.comp_const, SSet.comp_const]
      · rw [Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_snd, Category.assoc,
          SSet.ι₀_fst, Category.comp_id, Category.assoc, lift_snd, Category.comp_id]
    rw [← Category.assoc, hL, Category.assoc, ← uncurry_id_eq_ev, ← comp_evalAtVertex,
      Category.id_comp]
  have hCyl₁ : SSet.ι₁ ≫ cylA = 𝟙 A := by
    apply uncurry_injective
    dsimp only [cylA]
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    have hL : (D ◁ (SSet.ι₁ : A ⟶ A ⊗ D)) ≫
        lift (lift (fst D (A ⊗ D)) (snd D (A ⊗ D) ≫ snd A D) ≫ minDeltaOne)
          (snd D (A ⊗ D) ≫ fst A D) = 𝟙 (D ⊗ A) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc]
        have hMid : (D ◁ (SSet.ι₁ : A ⟶ A ⊗ D)) ≫
            lift (fst D (A ⊗ D)) (snd D (A ⊗ D) ≫ snd A D) =
            (𝟙 D ⊗ₘ SSet.stdSimplex.isTerminalObj₀.from A) ≫
              lift (fst D (Δ[0] : SSet.{1})) (SSet.const v₁) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, whiskerLeft_fst, Category.assoc, lift_fst,
              tensorHom_fst, Category.comp_id]
          · rw [Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_snd, Category.assoc,
              SSet.ι₁_snd, SSet.comp_const, Category.assoc, lift_snd, SSet.comp_const]
        rw [hMid, Category.assoc, minDeltaOne_right_one, tensorHom_fst, Category.comp_id,
          Category.id_comp]
      · rw [Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_snd, Category.assoc,
          SSet.ι₁_fst, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, hL, Category.id_comp]
  have hRangeC : Subcomplex.range ((i ▷ D) ≫ cylA) ≤ invertibleTransitions E := by
    apply range_le_fullSubcategory_of_vertices
    intro p
    let c : C _⦋0⦌ := (fst C D).app (op ⦋0⦌) p
    let t : D _⦋0⦌ := (snd C D).app (op ⦋0⦌) p
    obtain ⟨idx, hidx⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases idx
    · have hp : SSet.yonedaEquiv.symm p = SSet.yonedaEquiv.symm c ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact hidx.symm
      have hVal : (((i ▷ D) ≫ cylA).app (op ⦋0⦌) p) =
          (i ≫ evalAtVertex v₀ E ≫ constDiagram D E).app (op ⦋0⦌) c := by
        have h1 := congrArg SSet.yonedaEquiv
          (show SSet.yonedaEquiv.symm p ≫ (i ▷ D) ≫ cylA =
            SSet.yonedaEquiv.symm c ≫ (i ≫ evalAtVertex v₀ E ≫ constDiagram D E) by
              rw [hp, Category.assoc, ← Category.assoc SSet.ι₀, SSet.ι₀_comp,
                Category.assoc, hCyl₀])
        rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
      rw [hVal]
      change invertibleTransitionObjects E (SSet.HomotopyCategory.mk
        ((constDiagram D E).app (op ⦋0⦌) ((i ≫ evalAtVertex v₀ E).app (op ⦋0⦌) c)))
      rw [constDiagram_app_zero]
      exact (mem_fullSubcategory_obj_zero (invertibleTransitionObjects E) _).1
        ((mem_invertibleTransitions_vertex _).2 (isIso_homMk_const_edge _))
    · have hp : SSet.yonedaEquiv.symm p = SSet.yonedaEquiv.symm c ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · rw [Category.assoc, SSet.ι₁_snd, SSet.comp_const]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact hidx.symm
      have hVal : (((i ▷ D) ≫ cylA).app (op ⦋0⦌) p) = i.app (op ⦋0⦌) c := by
        have h1 := congrArg SSet.yonedaEquiv
          (show SSet.yonedaEquiv.symm p ≫ (i ▷ D) ≫ cylA = SSet.yonedaEquiv.symm c ≫ i by
            rw [hp, Category.assoc, ← Category.assoc SSet.ι₁, SSet.ι₁_comp,
              Category.assoc, hCyl₁, Category.comp_id])
        rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
      rw [hVal]
      exact (mem_fullSubcategory_obj_zero (invertibleTransitionObjects E) _).1 c.property
  let HC : SSet.Homotopy (ev₀C ≫ cToC) (𝟙 C) :=
    { h := Subcomplex.lift ((i ▷ D) ≫ cylA) hRangeC
      h₀ := by
        apply (cancel_mono i).1
        change (SSet.ι₀ ≫ Subcomplex.lift ((i ▷ D) ≫ cylA) hRangeC) ≫ i = (ev₀C ≫ cToC) ≫ i
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc SSet.ι₀, SSet.ι₀_comp,
          Category.assoc, hCyl₀]
        dsimp only [ev₀C, cToC, constToInvertible, i]
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι]
      h₁ := by
        apply (cancel_mono i).1
        change (SSet.ι₁ ≫ Subcomplex.lift ((i ▷ D) ≫ cylA) hRangeC) ≫ i = 𝟙 C ≫ i
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc SSet.ι₁, SSet.ι₁_comp,
          Category.assoc, hCyl₁, Category.comp_id, Category.id_comp]
      rel := ((SSet.Subcomplex.isInitialBot (X := C)).isInitialObj
        (tensorRight D)).hom_ext _ _ }
  have hHomC : AreHomotopic (ev₀C ≫ cToC) (𝟙 C) := by
    refine areHomotopic_of_homotopy HC fun c ↦ ?_
    refine isIso_homMk_of_fullSubcategory_ι ⟨invertibleTransitionObjects E, rfl⟩ _ ?_
    refine (isIso_homMk_iff _).2 fun d ↦ ?_
    obtain ⟨idx, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective d
    let ec : D ⟶ E := (functionSpaceVertexEquiv D E).symm c.val
    have hec : c.val = functionSpaceVertexEquiv D E ec := (Equiv.apply_symm_apply _ c.val).symm
    have hEdgeMap : (SSet.yonedaEquiv.symm ((homEdge HC c).map i).edge) ≫
        evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm idx) E =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm idx)) (𝟙 D) ≫ minDeltaOne ≫ ec := by
      have hhe : SSet.yonedaEquiv.symm ((homEdge HC c).map i).edge =
          lift (SSet.const c) (𝟙 D) ≫ ((i ▷ D) ≫ cylA) := by
        have h1 : ((homEdge HC c).map i).edge = i.app (op ⦋1⦌) (homEdge HC c).edge := rfl
        rw [h1, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc, Subcomplex.lift_ι]
      rw [hhe, comp_evalAtVertex]
      dsimp only [cylA]
      rw [← Category.assoc (lift (SSet.const c) (𝟙 D)), uncurry_natural_left, uncurry_curry]
      have hInner : ((lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm idx)) (𝟙 D) ≫
            (D ◁ (lift (SSet.const c) (𝟙 D) ≫ (i ▷ D)))) ≫
          lift (lift (fst D (A ⊗ D)) (snd D (A ⊗ D) ≫ snd A D) ≫ minDeltaOne)
            (snd D (A ⊗ D) ≫ fst A D)) =
          (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm idx)) (𝟙 D) ≫ minDeltaOne) ≫
            lift (𝟙 D) (SSet.const c.val) := by
        apply SSet.hom_ext
        intro n
        apply ConcreteCategory.hom_ext
        intro x
        rfl
      have hAssoc : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm idx)) (𝟙 D) ≫
          (D ◁ (lift (SSet.const c) (𝟙 D) ≫ (i ▷ D))) ≫
          lift (lift (fst D (A ⊗ D)) (snd D (A ⊗ D) ≫ snd A D) ≫ minDeltaOne)
            (snd D (A ⊗ D) ≫ fst A D) ≫ (ihom.ev D).app E =
          (((lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm idx)) (𝟙 D) ≫
            (D ◁ (lift (SSet.const c) (𝟙 D) ≫ (i ▷ D)))) ≫
            lift (lift (fst D (A ⊗ D)) (snd D (A ⊗ D) ≫ snd A D) ≫ minDeltaOne)
              (snd D (A ⊗ D) ≫ fst A D))) ≫ (ihom.ev D).app E := by
        simp only [Category.assoc]
      rw [hAssoc, hInner, Category.assoc, ← Category.assoc _ minDeltaOne ec]
      congr 1
    fin_cases idx
    · change SSet.yonedaEquiv.symm ((homEdge HC c).map i).edge ≫ evalAtVertex v₀ E =
          lift (SSet.const v₀) (𝟙 D) ≫ minDeltaOne ≫ ec at hEdgeMap
      rw [← Category.assoc, minDeltaOne_left_zero, SSet.const_comp] at hEdgeMap
      have hEvEq : (((homEdge HC c).map i).map (evalAtVertex v₀ E)).edge =
          (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const (ec.app (op ⦋0⦌) v₀) : D ⟶ E))).edge := by
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((homEdge HC c).map i).edge ≫
          evalAtVertex v₀ E) = _
        rw [hEdgeMap]
        rfl
      change IsIso (homMk (((homEdge HC c).map i).map (evalAtVertex v₀ E)))
      rw [isIso_homMk_of_edge_eq hEvEq]
      exact isIso_homMk_const_edge (ec.app (op ⦋0⦌) v₀)
    · change SSet.yonedaEquiv.symm ((homEdge HC c).map i).edge ≫ evalAtVertex v₁ E =
          lift (SSet.const v₁) (𝟙 D) ≫ minDeltaOne ≫ ec at hEdgeMap
      rw [← Category.assoc, minDeltaOne_left_one, Category.id_comp] at hEdgeMap
      have hEvEq : (((homEdge HC c).map i).map (evalAtVertex v₁ E)).edge =
          (SSet.Edge.mk' (SSet.yonedaEquiv ec)).edge := by
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((homEdge HC c).map i).edge ≫
          evalAtVertex v₁ E) = _
        rw [hEdgeMap]
        rfl
      change IsIso (homMk (((homEdge HC c).map i).map (evalAtVertex v₁ E)))
      rw [isIso_homMk_of_edge_eq hEvEq]
      exact (mem_invertibleTransitions_vertex ec).1 (hec ▸ c.property)
  have hCatEv₀ : SSet.categoricalEquivalences ev₀C :=
    (SSet.categoricalEquivalences_iff_exists_inverse ev₀C).2
      ⟨cToC, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHomC,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (by rw [hRetr]; exact AreHomotopic.refl _)⟩
  intro F V S _ hq
  have hqEv : IsLimitDiagram ((posetCone (· ∈ S) V ≫ F) ≫ ev₀C) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hCatEv₀ _).2 hq
  have hqConst : IsLimitDiagram (((posetCone (· ∈ S) V ≫ F) ≫ ev₀C) ≫ constDiagram D E) := by
    refine isLimitDiagram_functor_of_pointwise _ fun d ↦ ?_
    rw [Category.assoc, constDiagram_evalAtVertex, Category.comp_id]
    exact hqEv
  have hHomCone : AreHomotopic
      (((posetCone (· ∈ S) V ≫ F) ≫ ev₀C) ≫ constDiagram D E)
      ((posetCone (· ∈ S) V ≫ F) ≫ i) := by
    have hEq : ((posetCone (· ∈ S) V ≫ F) ≫ ev₀C) ≫ constDiagram D E =
        (posetCone (· ∈ S) V ≫ F) ≫ (ev₀C ≫ cToC) ≫ i := by
      dsimp only [cToC, constToInvertible, ev₀C, i, D]
      simp only [Category.assoc, Subcomplex.lift_ι]
    rw [hEq]
    simpa only [Category.id_comp] using (hHomC.comp_right i).comp_left (posetCone (· ∈ S) V ≫ F)
  exact (isLimitDiagram_iff_of_areHomotopic hHomCone).1 hqConst

/-! ### 3. Constant-in-`D` non-sheaf inside the coefficient subcategory -/

/-- Type presheaf `PLift (V = ⊤) → Bool` on `Opens Bool`: terminal (`1` point) on every proper
open and `2` global sections (`Bool`) on `⊤`. -/
def twoGlobalProperTerminalType : (Opens Bool)ᵒᵖ ⥤ Type 0 where
  obj V := PLift (V.unop = ⊤) → Bool
  map f := ↾fun s ⟨hW⟩ ↦ s ⟨top_unique (hW ▸ leOfHom f.unop)⟩

def twoGlobalProperTerminalConst : (Opens Bool)ᵒᵖ ⥤ SSet.{0} :=
  twoGlobalProperTerminalType ⋙ SimplicialObject.const (Type 0)

private theorem twoGlobalProperTerminalConst_kan (V : (Opens Bool)ᵒᵖ) :
    (twoGlobalProperTerminalConst.obj V).KanComplex :=
  kanComplex_const _

/-- Space-valued diagram on `TwoPoints` that is final on all proper opens and has `2` global
sections (`Bool`) on `⊤`. -/
def badTwoGlobalDiagram : nerve (Opens TwoPoints)ᵒᵖ ⟶ spaces.{0} :=
  strictPresheafDiagramOfSpace twoGlobalProperTerminalConst twoGlobalProperTerminalConst_kan

/-- `badTwoGlobalDiagram` has final values on `{⟨false⟩}`, `{⟨true⟩}`, and `⊥`, and `2` global
sections on `⊤`, hence is **not** a sheaf. -/
theorem not_isSheaf_badTwoGlobalDiagram : ¬ IsSheaf badTwoGlobalDiagram := by
  intro hShv
  let Uf : Opens Bool := ⟨{false}, isOpen_discrete _⟩
  let Ut : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  have hHC := hShv.isHomotopyCartesian_strict Uf Ut
  have hUfNe : Uf ≠ ⊤ := fun h ↦ Bool.noConfusion
    (Set.mem_singleton_iff.1 (show true ∈ Uf from h ▸ trivial))
  have hUtNe : Ut ≠ ⊤ := fun h ↦ Bool.noConfusion
    (Set.mem_singleton_iff.1 (show false ∈ Ut from h ▸ trivial))
  have hBotNe : Uf ⊓ Ut ≠ ⊤ := fun h ↦ hUfNe (top_unique (h ▸ inf_le_left))
  have hSupTop : Uf ⊔ Ut = ⊤ := by
    ext b; cases b <;> simp [Uf, Ut]
  let f := twoGlobalProperTerminalConst.map (homOfLE (inf_le_left : Uf ⊓ Ut ≤ Uf)).op
  let fstM := twoGlobalProperTerminalConst.map (homOfLE (le_sup_left : Uf ≤ Uf ⊔ Ut)).op
  let sndM := twoGlobalProperTerminalConst.map (homOfLE (le_sup_right : Ut ≤ Uf ⊔ Ut)).op
  let : (twoGlobalProperTerminalConst.obj (op (Uf ⊔ Ut))).KanComplex := kanComplex_const _
  let : (twoGlobalProperTerminalConst.obj (op Uf)).KanComplex := kanComplex_const _
  let : (twoGlobalProperTerminalConst.obj (op Ut)).KanComplex := kanComplex_const _
  let : (twoGlobalProperTerminalConst.obj (op (Uf ⊓ Ut))).KanComplex := kanComplex_const _
  have : Fibration f := fibration_const_of_unique
    { default := fun ⟨h⟩ ↦ (hBotNe h).elim
      uniq := fun _ ↦ funext fun ⟨h⟩ ↦ (hBotNe h).elim } _
  have hInv : HasSimplicialHomotopyInverse (pullback.lift fstM sndM hHC.w) :=
    (isHomotopyCartesian_iff_of_fibration hHC.toCommSq).1 hHC
  obtain ⟨invG, ⟨H₁⟩, -⟩ := hInv
  let gap := pullback.lift fstM sndM hHC.w
  let Ktop := twoGlobalProperTerminalConst.obj (op (Uf ⊔ Ut))
  have hEq0 : ∀ x : Ktop _⦋0⦌, invG.app (op ⦋0⦌) (gap.app (op ⦋0⦌) x) = x := by
    intro x
    have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app H₁.h₀ (op ⦋0⦌)) x
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app H₁.h₁ (op ⦋0⦌)) x
    change H₁.h.app (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) x) = invG.app (op ⦋0⦌) (gap.app (op ⦋0⦌) x) at h₀
    change H₁.h.app (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) x) = x at h₁
    let edgeX : (Ktop ⊗ (Δ[1] : SSet.{0})) _⦋1⦌ :=
      (Ktop.σ 0 x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hd1 : (Ktop ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (1 : Fin 2)).op edgeX =
        SSet.ι₀.app (op ⦋0⦌) x := Prod.ext rfl (SSet.stdSimplex.obj₀Equiv.injective rfl)
    have hd0 : (Ktop ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (0 : Fin 2)).op edgeX =
        SSet.ι₁.app (op ⦋0⦌) x := Prod.ext rfl (SSet.stdSimplex.obj₀Equiv.injective rfl)
    have hNat1 := H₁.h.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op edgeX
    have hNat0 := H₁.h.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op edgeX
    rw [hd1] at hNat1
    rw [hd0] at hNat0
    exact h₀.symm.trans (hNat1.trans (hNat0.symm.trans h₁))
  let b₀ : Ktop _⦋0⦌ := fun _ ↦ false
  let b₁ : Ktop _⦋0⦌ := fun _ ↦ true
  have hSubUf : Subsingleton ((twoGlobalProperTerminalConst.obj (op Uf)) _⦋0⦌) :=
    ⟨fun _ _ ↦ funext fun ⟨h⟩ ↦ (hUfNe h).elim⟩
  have hSubUt : Subsingleton ((twoGlobalProperTerminalConst.obj (op Ut)) _⦋0⦌) :=
    ⟨fun _ _ ↦ funext fun ⟨h⟩ ↦ (hUtNe h).elim⟩
  have hGapEq : gap.app (op ⦋0⦌) b₀ = gap.app (op ⦋0⦌) b₁ := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      exact hSubUf.elim _ _
    · apply SSet.yonedaEquiv.injective
      exact hSubUt.elim _ _
  have hbEq : b₀ = b₁ := by
    have h0 := hEq0 b₀
    rw [hGapEq] at h0
    exact h0.symm.trans (hEq0 b₁)
  exact Bool.false_ne_true (congrFun hbEq ⟨hSupTop⟩)

/-- **Control 2 (`badConstDiagram_mem_range_not_sheaf`)**:
The constant-in-`Δ[1]` diagram of `badTwoGlobalDiagram` belongs to
`Subcomplex.range ((ihom U).map (invertibleTransitions spaces.{0}).ι)` (every open's `Δ[1]`-value
has invertible transition), yet does **not** belong to `sheavesOfSpace TwoPoints A` (nor to the
intersection `range ((ihom U).map i) ⊓ sheavesOfSpace TwoPoints A`). -/
theorem badConstDiagram_mem_range_not_sheaf :
    let U := nerve (Opens TwoPoints)ᵒᵖ
    let D : SSet.{1} := Δ[1]
    let A := (ihom D).obj spaces.{0}
    let i := (invertibleTransitions spaces.{0}).ι
    let H : U ⟶ A := badTwoGlobalDiagram ≫ constDiagram D spaces.{0}
    let x : ((ihom U).obj A) _⦋0⦌ := functionSpaceVertexEquiv U A H
    x ∈ (Subcomplex.range ((ihom U).map i)).obj (op ⦋0⦌) ∧
      x ∉ (sheavesOfSpace TwoPoints A).obj (op ⦋0⦌) ∧
      x ∉ (Subcomplex.range
        ((sheavesOfSpace TwoPoints (invertibleTransitions spaces.{0} : SSet.{1})).ι ≫
          (ihom U).map i)).obj (op ⦋0⦌) := by
  let U := nerve (Opens TwoPoints)ᵒᵖ
  let D : SSet.{1} := Δ[1]
  let A := (ihom D).obj spaces.{0}
  let i := (invertibleTransitions spaces.{0}).ι
  let H : U ⟶ A := badTwoGlobalDiagram ≫ constDiagram D spaces.{0}
  let x : ((ihom U).obj A) _⦋0⦌ := functionSpaceVertexEquiv U A H
  have hInRange : x ∈ (Subcomplex.range ((ihom U).map i)).obj (op ⦋0⦌) := by
    refine ⟨functionSpaceVertexEquiv U _ (badTwoGlobalDiagram ≫ constToInvertible spaces.{0}), ?_⟩
    rw [SSet.functionSpaceVertexEquiv_post, Category.assoc]
    dsimp only [constToInvertible, i, H, x]
    rw [Subcomplex.lift_ι]
  have hNotSheaf : x ∉ (sheavesOfSpace TwoPoints A).obj (op ⦋0⦌) := by
    rw [mem_sheavesOfSpace_vertex]
    intro hShv
    have hEv := (isSheaf_functor_iff (admitsCoveringSieveLimits_spaces_of_small TwoPoints) H).1
      hShv v₀
    dsimp only [H] at hEv
    rw [Category.assoc, constDiagram_evalAtVertex, Category.comp_id] at hEv
    exact not_isSheaf_badTwoGlobalDiagram hEv
  refine ⟨hInRange, hNotSheaf, ?_⟩
  rw [range_sheavesOfSpace_comp_ihom_map_eq_inf (invertibleTransitionObjects spaces.{0})
    (preservesCoveringSieveLimits_invertibleTransitions_ι TwoPoints spaces.{0})]
  exact fun hMem ↦ hNotSheaf hMem.2

/-! ### 4. Varying-in-`Δ[1]` sheaf outside the coefficient subcategory (`sheafCurryingIso`) -/

private def sliceFunctor (i : Fin 2) : (Opens Bool)ᵒᵖ ⥤ ((Opens Bool)ᵒᵖ × ULift.{0} (Fin 2)) where
  obj V := (V, ULift.up i)
  map f := (f, 𝟙 _)

/-- Zero-`if` family functor `((Opens Bool)ᵒᵖ × ULift (Fin 2)) ⥤ Type 0` whose `0`-slice is terminal
(`1` point everywhere) and whose `1`-slice is the skyscraper sheaf `PLift (false ∈ V) → Bool` (`2`
points over `{false}` and `⊤`, `1` point over `{true}` and `⊥`). -/
private def oneToTwoTypeFamily : ((Opens Bool)ᵒᵖ × ULift.{0} (Fin 2)) ⥤ Type 0 where
  obj p := { s : PLift (false ∈ p.1.unop) → Bool // p.2.down = 0 → ∀ h, s h = false }
  map {p q} φ := ↾fun ⟨s, hs⟩ ↦
    ⟨fun ⟨hw⟩ ↦ s ⟨leOfHom φ.1.unop hw⟩,
     fun hq0 ⟨hw⟩ ↦ hs
      (by
        have hle : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom φ.2)
        rw [hq0] at hle
        exact Fin.ext (Nat.eq_zero_of_le_zero hle))
      ⟨leOfHom φ.1.unop hw⟩⟩

private def oneToTwoConstFamily : ((Opens Bool)ᵒᵖ × ULift.{0} (Fin 2)) ⥤ SSet.{0} :=
  oneToTwoTypeFamily ⋙ SimplicialObject.const (Type 0)

private theorem oneToTwoConstFamily_kan (p : (Opens Bool)ᵒᵖ × ULift.{0} (Fin 2)) :
    (oneToTwoConstFamily.obj p).KanComplex :=
  kanComplex_const _

private def opensTimesDeltaOneToLiftedNerve :
    nerve (Opens TwoPoints)ᵒᵖ ⊗ (Δ[1] : SSet.{1}) ⟶
      (SSet.uliftFunctor.{1, 0}).obj (nerve ((Opens Bool)ᵒᵖ × ULift.{0} (Fin 2))) where
  app _ := ↾fun p ↦ ULift.up
    { obj := fun k ↦
        (op (boolOpensIso (p.1.obj k).unop),
         ULift.up ((SSet.stdSimplex.objEquiv p.2).toOrderHom k))
      map := fun {i j} hij ↦
        ((homOfLE (boolOpensIso.monotone (leOfHom (p.1.map hij).unop))).op,
         homOfLE (ULift.up_le.2 ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone
           (leOfHom hij)))) }
  naturality _ _ _ := rfl

/-- Diagram `nerve (Opens TwoPoints)ᵒᵖ ⟶ (ihom Δ[1]).obj spaces.{0}` whose transition over
`{⟨false⟩}` is the non-equivalence `1 → Bool`. -/
def nonInvertibleSheafDiagram :
    nerve (Opens TwoPoints)ᵒᵖ ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
  curry ((β_ (Δ[1] : SSet.{1}) (nerve (Opens TwoPoints)ᵒᵖ)).hom ≫
    opensTimesDeltaOneToLiftedNerve ≫
    strictKanDiagramNerve oneToTwoConstFamily oneToTwoConstFamily_kan)

/-- `i`-th parameter slice of `nonInvertibleSheafDiagram` (`i : Fin 2`). -/
def nonInvertibleSlice (i : Fin 2) : nerve (Opens TwoPoints)ᵒᵖ ⟶ spaces.{0} :=
  strictPresheafDiagramOfSpace (sliceFunctor i ⋙ oneToTwoConstFamily)
    (fun V ↦ oneToTwoConstFamily_kan ((sliceFunctor i).obj V))

theorem nonInvertibleSheafDiagram_eval (i : Fin 2) :
    nonInvertibleSheafDiagram ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm i) spaces.{0} =
      nonInvertibleSlice i := by
  rw [nonInvertibleSheafDiagram, comp_evalAtVertex, uncurry_curry]
  have hi : (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (nerve (Opens TwoPoints)ᵒᵖ)) ≫
      (β_ (Δ[1] : SSet.{1}) (nerve (Opens TwoPoints)ᵒᵖ)).hom) ≫
      opensTimesDeltaOneToLiftedNerve =
      (nerveOpLiftIso boolOpensIso).hom ≫
        (SSet.uliftFunctor.{1, 0}).map (nerveMap (sliceFunctor i)) :=
    rfl
  calc
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (nerve (Opens TwoPoints)ᵒᵖ)) ≫
        (β_ (Δ[1] : SSet.{1}) (nerve (Opens TwoPoints)ᵒᵖ)).hom ≫
        opensTimesDeltaOneToLiftedNerve ≫
        strictKanDiagramNerve oneToTwoConstFamily oneToTwoConstFamily_kan
      = ((lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (nerve (Opens TwoPoints)ᵒᵖ)) ≫
          (β_ (Δ[1] : SSet.{1}) (nerve (Opens TwoPoints)ᵒᵖ)).hom) ≫
          opensTimesDeltaOneToLiftedNerve) ≫
          strictKanDiagramNerve oneToTwoConstFamily oneToTwoConstFamily_kan := by
        simp only [Category.assoc]
    _ = (nerveOpLiftIso boolOpensIso).hom ≫
        ((SSet.uliftFunctor.{1, 0}).map (nerveMap (sliceFunctor i)) ≫
          strictKanDiagramNerve oneToTwoConstFamily oneToTwoConstFamily_kan) := by
        rw [hi, Category.assoc]
    _ = nonInvertibleSlice i := by
        rw [strictKanDiagramNerve_restrict (sliceFunctor i) oneToTwoConstFamily
          oneToTwoConstFamily_kan]
        rfl

/-- Both parameter slices `0` and `1` of `nonInvertibleSheafDiagram` satisfy `IsSheaf`, so
`nonInvertibleSheafDiagram` satisfies `IsSheaf`. -/
theorem isSheaf_nonInvertibleSheafDiagram : IsSheaf nonInvertibleSheafDiagram := by
  have hfUf : false ∈ boolOpensIso (pointOpen false) :=
    show (⟨false⟩ : TwoPoints) ∈ pointOpen false from rfl
  have hnfUt : false ∉ boolOpensIso (pointOpen true) := fun h ↦
    Bool.noConfusion (ULift.up.inj (Set.mem_singleton_iff.1 h))
  refine isSheaf_functor_of_pointwise nonInvertibleSheafDiagram fun d ↦ ?_
  obtain ⟨idx, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective d
  rw [nonInvertibleSheafDiagram_eval idx]
  fin_cases idx
  · refine isSheaf_of_typePresheaf_bool (sliceFunctor 0 ⋙ oneToTwoTypeFamily)
      { default := ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩
        uniq := fun ⟨s, hs⟩ ↦ Subtype.ext (funext fun h ↦ hs rfl h) }
      { default := ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩
        uniq := fun ⟨s, hs⟩ ↦ Subtype.ext (funext fun h ↦ hs rfl h) }
      ⟨fun ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ _ ↦ Subtype.ext (funext fun h ↦ (h₁ rfl h).trans (h₂ rfl h).symm),
       fun ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ ↦ ⟨⟨fun _ ↦ false, fun _ _ ↦ rfl⟩,
        Prod.ext (Subtype.ext (funext fun h ↦ (ha rfl h).symm))
          (Subtype.ext (funext fun h ↦ (hb rfl h).symm))⟩⟩
  · refine isSheaf_of_typePresheaf_bool (sliceFunctor 1 ⋙ oneToTwoTypeFamily)
      { default := ⟨fun h ↦ h.down.elim, fun h ↦ absurd h (by decide)⟩
        uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun h ↦ h.down.elim) }
      { default := ⟨fun h ↦ (hnfUt h.down.2).elim, fun h ↦ absurd h (by decide)⟩
        uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun h ↦ (hnfUt h.down.2).elim) }
      ⟨fun ⟨s₁, _⟩ ⟨s₂, _⟩ hp ↦ Subtype.ext (funext fun ⟨_⟩ ↦
        congrFun (congrArg Subtype.val (congrArg Prod.fst hp)) ⟨hfUf⟩),
       fun ⟨⟨a, _⟩, ⟨_, _⟩⟩ ↦ ⟨⟨fun _ ↦ a ⟨hfUf⟩, fun h ↦ absurd h (by decide)⟩,
        Prod.ext (Subtype.ext (funext fun _ ↦ rfl))
          (Subtype.ext (funext fun h ↦ (hnfUt h.down).elim))⟩⟩

private theorem delta_yoneda_functionSpaceVertexEquiv_symm {E₀ : SSet.{1}}
    (w : ((ihom (Δ[1] : SSet.{1})).obj E₀) _⦋0⦌) :
    E₀.δ 1 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{1}) E₀).symm w)) =
      (evalAtVertex v₀ E₀).app (op ⦋0⦌) w ∧
    E₀.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{1}) E₀).symm w)) =
      (evalAtVertex v₁ E₀).app (op ⦋0⦌) w := by
  let g := (functionSpaceVertexEquiv (Δ[1] : SSet.{1}) E₀).symm w
  have hw : w = functionSpaceVertexEquiv (Δ[1] : SSet.{1}) E₀ g :=
    (Equiv.apply_symm_apply _ w).symm
  have hδ1 : ((Δ[1] : SSet.{1}).map (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = v₀ := by
    apply SSet.stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]; rfl
  have hδ0 : ((Δ[1] : SSet.{1}).map (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = v₁ := by
    apply SSet.stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]; rfl
  refine ⟨?_, ?_⟩
  · refine ((g.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (g.app (op ⦋0⦌)) hδ1)).trans ?_
    exact (hw ▸ evalAtVertex_app_functionSpaceVertexEquiv g v₀).symm
  · refine ((g.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (g.app (op ⦋0⦌)) hδ0)).trans ?_
    exact (hw ▸ evalAtVertex_app_functionSpaceVertexEquiv g v₁).symm

/-- **Control 3 (`nonInvertibleSheaf_mem_sheaves_not_range`)**:
`nonInvertibleSheafDiagram` belongs to `sheavesOfSpace TwoPoints ((ihom Δ[1]).obj spaces.{0})` and
maps under `sheafCurryingIso` to an edge of `sheavesOfSpace TwoPoints spaces.{0}`, yet does **not**
belong to `Subcomplex.range ((ihom U).map (invertibleTransitions spaces.{0}).ι)` because its value
over `{⟨false⟩}` is the non-equivalence `1 → Bool`. -/
theorem nonInvertibleSheaf_mem_sheaves_not_range :
    let U := nerve (Opens TwoPoints)ᵒᵖ
    let D : SSet.{1} := Δ[1]
    let A := (ihom D).obj spaces.{0}
    let i := (invertibleTransitions spaces.{0}).ι
    let hLim := admitsCoveringSieveLimits_spaces_of_small TwoPoints
    let x : ((ihom U).obj A) _⦋0⦌ := functionSpaceVertexEquiv U A nonInvertibleSheafDiagram
    x ∈ (sheavesOfSpace TwoPoints A).obj (op ⦋0⦌) ∧
      x ∉ (Subcomplex.range ((ihom U).map i)).obj (op ⦋0⦌) ∧
      ((sheafCurryingIso TwoPoints D spaces.{0} hLim).hom ≫
        evalAtVertex v₀ (sheavesOfSpace TwoPoints spaces.{0} : SSet.{1}) ≫
        sheafEvaluation spaces.{0} (pointOpen false)).app (op ⦋0⦌)
          ⟨x, (mem_sheavesOfSpace_vertex _).2 isSheaf_nonInvertibleSheafDiagram⟩ =
        (nonInvertibleSlice 0).app (op ⦋0⦌) (posetOpVertex (pointOpen false)) := by
  let U := nerve (Opens TwoPoints)ᵒᵖ
  let D : SSet.{1} := Δ[1]
  let A := (ihom D).obj spaces.{0}
  let i := (invertibleTransitions spaces.{0}).ι
  let hLim := admitsCoveringSieveLimits_spaces_of_small TwoPoints
  let x : ((ihom U).obj A) _⦋0⦌ := functionSpaceVertexEquiv U A nonInvertibleSheafDiagram
  have hxShv : x ∈ (sheavesOfSpace TwoPoints A).obj (op ⦋0⦌) :=
    (mem_sheavesOfSpace_vertex _).2 isSheaf_nonInvertibleSheafDiagram
  have hxNotRange : x ∉ (Subcomplex.range ((ihom U).map i)).obj (op ⦋0⦌) := by
    rw [range_ihom_map_fullSubcategory_ι_eq, mem_coefficientDiagrams_vertex]
    intro hAll
    have hPf := hAll (posetOpVertex (pointOpen false))
    let wPf := nonInvertibleSheafDiagram.app (op ⦋0⦌) (posetOpVertex (pointOpen false))
    let gPf : D ⟶ spaces.{0} := (functionSpaceVertexEquiv D spaces.{0}).symm wPf
    let edgePf : spaces.{0} _⦋1⦌ := SSet.yonedaEquiv gPf
    let ePf := SSet.Edge.mk' edgePf
    have hIsoPf : IsIso (spacesπ₀.map (homMk ePf)) := by
      have : IsIso (homMk ePf) := hPf
      exact spacesπ₀.map_isIso (homMk ePf)
    have hBij : Function.Bijective (spacesπ₀.map (homMk ePf)) :=
      (ConcreteCategory.isIso_iff_bijective (spacesπ₀.map (homMk ePf))).1 hIsoPf
    have hEnds := delta_yoneda_functionSpaceVertexEquiv_symm wPf
    have hSrc : spaces.{0}.δ 1 edgePf =
        (nonInvertibleSlice 0).app (op ⦋0⦌) (posetOpVertex (pointOpen false)) := by
      refine hEnds.1.trans ?_
      change (nonInvertibleSheafDiagram ≫ evalAtVertex v₀ spaces.{0}).app (op ⦋0⦌)
        (posetOpVertex (pointOpen false)) = _
      rw [nonInvertibleSheafDiagram_eval 0]
    have hTgt : spaces.{0}.δ 0 edgePf =
        (nonInvertibleSlice 1).app (op ⦋0⦌) (posetOpVertex (pointOpen false)) := by
      refine hEnds.2.trans ?_
      change (nonInvertibleSheafDiagram ≫ evalAtVertex v₁ spaces.{0}).app (op ⦋0⦌)
        (posetOpVertex (pointOpen false)) = _
      rw [nonInvertibleSheafDiagram_eval 1]
    have hSubSrc : Subsingleton (spacesπ₀.obj (SSet.HomotopyCategory.mk (spaces.{0}.δ 1 edgePf))) := by
      change Subsingleton (π₀ (spaces.vertexEquiv (spaces.{0}.δ 1 edgePf)).obj)
      have hEqSrc : spaces.{0}.δ 1 edgePf = spaces.ofKan (discreteKan
          ((sliceFunctor 0 ⋙ oneToTwoTypeFamily).obj (op (boolOpensIso (pointOpen false))))) := by
        rw [hSrc, nonInvertibleSlice, strictPresheafDiagramOfSpace, strictPresheafDiagram_vertex]
        exact congrArg spaces.ofKan (ObjectProperty.FullSubcategory.ext rfl)
      let : Subsingleton
          ((sliceFunctor 0 ⋙ oneToTwoTypeFamily).obj (op (boolOpensIso (pointOpen false)))) :=
        ⟨fun ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ ↦ Subtype.ext (funext fun h ↦ (h₁ rfl h).trans (h₂ rfl h).symm)⟩
      exact (discretePointEquiv hEqSrc).subsingleton
    have hTwoTgt : ∃ a b : spacesπ₀.obj (SSet.HomotopyCategory.mk (spaces.{0}.δ 0 edgePf)),
        a ≠ b := by
      change ∃ a b : π₀ (spaces.vertexEquiv (spaces.{0}.δ 0 edgePf)).obj, a ≠ b
      have hEqTgt : spaces.{0}.δ 0 edgePf = spaces.ofKan (discreteKan
          ((sliceFunctor 1 ⋙ oneToTwoTypeFamily).obj (op (boolOpensIso (pointOpen false))))) := by
        rw [hTgt, nonInvertibleSlice, strictPresheafDiagramOfSpace, strictPresheafDiagram_vertex]
        exact congrArg spaces.ofKan (ObjectProperty.FullSubcategory.ext rfl)
      let eqv := discretePointEquiv hEqTgt
      refine ⟨eqv.symm ⟨fun _ ↦ false, fun h ↦ absurd h (by decide)⟩,
        eqv.symm ⟨fun _ ↦ true, fun h ↦ absurd h (by decide)⟩, fun h ↦ ?_⟩
      have h' := congrArg Subtype.val (eqv.symm.injective h)
      have hf : false ∈ boolOpensIso (pointOpen false) :=
        show (⟨false⟩ : TwoPoints) ∈ pointOpen false from rfl
      exact Bool.false_ne_true (congrFun h' ⟨hf⟩)
    obtain ⟨a, b, hab⟩ := hTwoTgt
    obtain ⟨sa, rfl⟩ := hBij.2 a
    obtain ⟨sb, rfl⟩ := hBij.2 b
    exact hab (congrArg _ (hSubSrc.elim sa sb))
  refine ⟨hxShv, hxNotRange, ?_⟩
  rw [sheafCurryingIso_hom_evalAtVertex_sheafEvaluation]
  change (evalAtVertex v₀ spaces.{0}).app (op ⦋0⦌)
      ((sheafEvaluation A (pointOpen false)).app (op ⦋0⦌) ⟨x, hxShv⟩) = _
  rw [sheafEvaluation_app_vertex]
  dsimp only [x]
  rw [Equiv.symm_apply_apply]
  change (nonInvertibleSheafDiagram ≫ evalAtVertex v₀ spaces.{0}).app (op ⦋0⦌)
    (posetOpVertex (pointOpen false)) = _
  rw [nonInvertibleSheafDiagram_eval 0]

/-! ### 5. Single-parameter evaluation insufficient + `presheaves D₀` specialization -/

/-- Zero-`if` family `((Opens Bool)ᵒᵖ × ULift (Fin 2)) ⥤ Type 0` whose `0`-slice is
`twoGlobalProperTerminalType` (`¬ IsSheaf`) and whose `1`-slice is terminal (`IsSheaf`). -/
private def badToTerminalTypeFamily : ((Opens Bool)ᵒᵖ × ULift.{0} (Fin 2)) ⥤ Type 0 where
  obj p := PLift (p.1.unop = ⊤ ∧ p.2.down = 0) → Bool
  map {p q} φ := ↾fun s ⟨hW, hq0⟩ ↦
    s ⟨⟨top_unique (hW ▸ leOfHom φ.1.unop),
        by
          have hle : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom φ.2)
          rw [hq0] at hle
          exact Fin.ext (Nat.eq_zero_of_le_zero hle)⟩⟩

private def badToTerminalConstFamily : ((Opens Bool)ᵒᵖ × ULift.{0} (Fin 2)) ⥤ SSet.{0} :=
  badToTerminalTypeFamily ⋙ SimplicialObject.const (Type 0)

private theorem badToTerminalConstFamily_kan (p : (Opens Bool)ᵒᵖ × ULift.{0} (Fin 2)) :
    (badToTerminalConstFamily.obj p).KanComplex :=
  kanComplex_const _

/-- Diagram `nerve (Opens TwoPoints)ᵒᵖ ⟶ (ihom Δ[1]).obj spaces.{0}` corresponding to the natural
transformation from the non-sheaf (`0`-slice) to the terminal sheaf (`1`-slice). -/
def badToTerminalDiagram :
    nerve (Opens TwoPoints)ᵒᵖ ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
  curry ((β_ (Δ[1] : SSet.{1}) (nerve (Opens TwoPoints)ᵒᵖ)).hom ≫
    opensTimesDeltaOneToLiftedNerve ≫
    strictKanDiagramNerve badToTerminalConstFamily badToTerminalConstFamily_kan)

/-- **Control 4 (`single_parameter_insufficient`)**:
Evaluating `badToTerminalDiagram` at parameter vertex `1` yields a sheaf, whereas evaluating at
parameter vertex `0` yields a non-sheaf, so `badToTerminalDiagram` is **not** a sheaf. -/
theorem single_parameter_insufficient :
    IsSheaf (badToTerminalDiagram ≫ evalAtVertex v₁ spaces.{0}) ∧
      ¬ IsSheaf (badToTerminalDiagram ≫ evalAtVertex v₀ spaces.{0}) ∧
      ¬ IsSheaf badToTerminalDiagram := by
  have hEv (i : Fin 2) :
      badToTerminalDiagram ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm i) spaces.{0} =
        strictPresheafDiagramOfSpace (sliceFunctor i ⋙ badToTerminalConstFamily)
          (fun V ↦ badToTerminalConstFamily_kan ((sliceFunctor i).obj V)) := by
    rw [badToTerminalDiagram, comp_evalAtVertex, uncurry_curry]
    have hi : (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (nerve (Opens TwoPoints)ᵒᵖ)) ≫
        (β_ (Δ[1] : SSet.{1}) (nerve (Opens TwoPoints)ᵒᵖ)).hom) ≫
        opensTimesDeltaOneToLiftedNerve =
        (nerveOpLiftIso boolOpensIso).hom ≫
          (SSet.uliftFunctor.{1, 0}).map (nerveMap (sliceFunctor i)) :=
      rfl
    calc
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (nerve (Opens TwoPoints)ᵒᵖ)) ≫
          (β_ (Δ[1] : SSet.{1}) (nerve (Opens TwoPoints)ᵒᵖ)).hom ≫
          opensTimesDeltaOneToLiftedNerve ≫
          strictKanDiagramNerve badToTerminalConstFamily badToTerminalConstFamily_kan
        = ((lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (nerve (Opens TwoPoints)ᵒᵖ)) ≫
            (β_ (Δ[1] : SSet.{1}) (nerve (Opens TwoPoints)ᵒᵖ)).hom) ≫
            opensTimesDeltaOneToLiftedNerve) ≫
            strictKanDiagramNerve badToTerminalConstFamily badToTerminalConstFamily_kan := by
          simp only [Category.assoc]
      _ = (nerveOpLiftIso boolOpensIso).hom ≫
          ((SSet.uliftFunctor.{1, 0}).map (nerveMap (sliceFunctor i)) ≫
            strictKanDiagramNerve badToTerminalConstFamily badToTerminalConstFamily_kan) := by
          rw [hi, Category.assoc]
      _ = strictPresheafDiagramOfSpace (sliceFunctor i ⋙ badToTerminalConstFamily)
          (fun V ↦ badToTerminalConstFamily_kan ((sliceFunctor i).obj V)) := by
          rw [strictKanDiagramNerve_restrict (sliceFunctor i) badToTerminalConstFamily
            badToTerminalConstFamily_kan]
          rfl
  have hSheaf1 : IsSheaf (badToTerminalDiagram ≫ evalAtVertex v₁ spaces.{0}) := by
    rw [hEv 1]
    exact isSheaf_of_typePresheaf_bool (sliceFunctor 1 ⋙ badToTerminalTypeFamily)
      { default := fun ⟨h⟩ ↦ absurd h.2 (by decide)
        uniq := fun _ ↦ funext fun ⟨h⟩ ↦ absurd h.2 (by decide) }
      { default := fun ⟨h⟩ ↦ absurd h.2 (by decide)
        uniq := fun _ ↦ funext fun ⟨h⟩ ↦ absurd h.2 (by decide) }
      ⟨fun _ _ _ ↦ funext fun ⟨h⟩ ↦ absurd h.2 (by decide),
       fun _ ↦ ⟨fun ⟨h⟩ ↦ absurd h.2 (by decide),
        Prod.ext (funext fun ⟨h⟩ ↦ absurd h.2 (by decide))
          (funext fun ⟨h⟩ ↦ absurd h.2 (by decide))⟩⟩
  have hNotSheaf0 : ¬ IsSheaf (badToTerminalDiagram ≫ evalAtVertex v₀ spaces.{0}) := by
    rw [hEv 0]
    intro hShv
    let Uf : Opens Bool := ⟨{false}, isOpen_discrete _⟩
    let Ut : Opens Bool := ⟨{true}, isOpen_discrete _⟩
    have hHC := hShv.isHomotopyCartesian_strict Uf Ut
    have hUfNe : Uf ≠ ⊤ := fun h ↦ Bool.noConfusion
      (Set.mem_singleton_iff.1 (show true ∈ Uf from h ▸ trivial))
    have hUtNe : Ut ≠ ⊤ := fun h ↦ Bool.noConfusion
      (Set.mem_singleton_iff.1 (show false ∈ Ut from h ▸ trivial))
    have hBotNe : Uf ⊓ Ut ≠ ⊤ := fun h ↦ hUfNe (top_unique (h ▸ inf_le_left))
    have hSupTop : Uf ⊔ Ut = ⊤ := by ext b; cases b <;> simp [Uf, Ut]
    let G0 := sliceFunctor 0 ⋙ badToTerminalConstFamily
    let f := G0.map (homOfLE (inf_le_left : Uf ⊓ Ut ≤ Uf)).op
    let fstM := G0.map (homOfLE (le_sup_left : Uf ≤ Uf ⊔ Ut)).op
    let sndM := G0.map (homOfLE (le_sup_right : Ut ≤ Uf ⊔ Ut)).op
    let : (G0.obj (op (Uf ⊔ Ut))).KanComplex := kanComplex_const _
    let : (G0.obj (op Uf)).KanComplex := kanComplex_const _
    let : (G0.obj (op Ut)).KanComplex := kanComplex_const _
    let : (G0.obj (op (Uf ⊓ Ut))).KanComplex := kanComplex_const _
    have : Fibration f := fibration_const_of_unique
      { default := fun ⟨h⟩ ↦ (hBotNe h.1).elim
        uniq := fun _ ↦ funext fun ⟨h⟩ ↦ (hBotNe h.1).elim } _
    obtain ⟨invG, ⟨H₁⟩, -⟩ := (isHomotopyCartesian_iff_of_fibration hHC.toCommSq).1 hHC
    let gap := pullback.lift fstM sndM hHC.w
    let Ktop := G0.obj (op (Uf ⊔ Ut))
    have hEq0 : ∀ x : Ktop _⦋0⦌, invG.app (op ⦋0⦌) (gap.app (op ⦋0⦌) x) = x := by
      intro x
      have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app H₁.h₀ (op ⦋0⦌)) x
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app H₁.h₁ (op ⦋0⦌)) x
      change H₁.h.app (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) x) = invG.app (op ⦋0⦌) (gap.app (op ⦋0⦌) x) at h₀
      change H₁.h.app (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) x) = x at h₁
      let edgeX : (Ktop ⊗ (Δ[1] : SSet.{0})) _⦋1⦌ :=
        (Ktop.σ 0 x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hd1 : (Ktop ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (1 : Fin 2)).op edgeX =
          SSet.ι₀.app (op ⦋0⦌) x := Prod.ext rfl (SSet.stdSimplex.obj₀Equiv.injective rfl)
      have hd0 : (Ktop ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (0 : Fin 2)).op edgeX =
          SSet.ι₁.app (op ⦋0⦌) x := Prod.ext rfl (SSet.stdSimplex.obj₀Equiv.injective rfl)
      have hNat1 := H₁.h.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op edgeX
      have hNat0 := H₁.h.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op edgeX
      rw [hd1] at hNat1; rw [hd0] at hNat0
      exact h₀.symm.trans (hNat1.trans (hNat0.symm.trans h₁))
    let b₀ : Ktop _⦋0⦌ := fun _ ↦ false
    let b₁ : Ktop _⦋0⦌ := fun _ ↦ true
    have hGapEq : gap.app (op ⦋0⦌) b₀ = gap.app (op ⦋0⦌) b₁ := by
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        exact funext fun ⟨h⟩ ↦ (hUfNe h.1).elim
      · apply SSet.yonedaEquiv.injective
        exact funext fun ⟨h⟩ ↦ (hUtNe h.1).elim
    have hbEq : b₀ = b₁ := by
      have h0 := hEq0 b₀
      rw [hGapEq] at h0
      exact h0.symm.trans (hEq0 b₁)
    exact Bool.false_ne_true (congrFun hbEq ⟨⟨hSupTop, rfl⟩⟩)
  refine ⟨hSheaf1, hNotSheaf0, fun hShv ↦ hNotSheaf0 ?_⟩
  exact (isSheaf_functor_iff (admitsCoveringSieveLimits_spaces_of_small TwoPoints)
    badToTerminalDiagram).1 hShv v₀

/-- **Control 5a (`presheafCurryingOnTwoPoints`)**:
Exercises `presheafSheafCurryingIso` and `presheafNerveSheafCurryingIso` on `TwoPoints` for the
small category `ULift.{0} (Fin 2)`. -/
def presheafCurryingOnTwoPoints :
    (sheavesOfSpace TwoPoints (presheaves (nerve (ULift.{0} (Fin 2)))) : SSet.{1}) ≅
      (ihom ((SSet.uliftFunctor.{1, 0}).obj (nerve (ULift.{0} (Fin 2))ᵒᵖ))).obj
        (sheavesOfSpace TwoPoints spaces.{0} : SSet.{1}) :=
  presheafNerveSheafCurryingIso (fun V S _ ↦ small_nerve_posetSubBelow_of_small V S)
    (ULift.{0} (Fin 2))

private theorem const_app_zero {X Y : SSet.{1}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ := by
    ext i
    exact congrArg Fin.val (Fin.eq_zero i).symm
  rw [h, op_id, Y.map_id]
  rfl

private theorem isFinal_functionSpace_const {K E : SSet.{1}} [E.Quasicategory] {y : E _⦋0⦌}
    (hy : IsFinal E y) :
    IsFinal ((ihom K).obj E) (functionSpaceVertexEquiv K E (SSet.const y)) := by
  let : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory K E
  let : IsEmpty (posetSubBelow (· ∈ (∅ : Set (Opens TwoPoints))) (⊥ : Opens TwoPoints)) :=
    ⟨fun x ↦ x.2.2⟩
  rw [← const_app_zero (functionSpaceVertexEquiv K E (SSet.const y))
    (posetOpVertex (⊥ : Opens TwoPoints))]
  refine (isFinal_iff_isLimitDiagram_posetCone_empty (· ∈ (∅ : Set (Opens TwoPoints)))
    (SSet.const (functionSpaceVertexEquiv K E (SSet.const y))) (⊥ : Opens TwoPoints)).2 ?_
  refine isLimitDiagram_functor_of_pointwise _ fun k ↦ ?_
  rw [Category.assoc, SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv,
    const_app_zero y k]
  refine (isFinal_iff_isLimitDiagram_posetCone_empty (· ∈ (∅ : Set (Opens TwoPoints)))
    (SSet.const y) (⊥ : Opens TwoPoints)).1 ?_
  rwa [const_app_zero y (posetOpVertex (⊥ : Opens TwoPoints))]

/-- The two-element poset `ULift.{0} (Fin 2)` as a small index category. -/
abbrev Fin2Cat := ULift.{0} (Fin 2)

/-- The presheaf quasicategory `presheaves (nerve (ULift.{0} (Fin 2)))`. -/
abbrev fin2Presheaves : SSet.{1} :=
  presheaves (nerve Fin2Cat)

private theorem exists_isHFinal_fin2Presheaves :
    ∃ y : fin2Presheaves _⦋0⦌, SimplicialMap.IsHFinal y := by
  let K : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj (nerve Fin2Cat).op
  let y : fin2Presheaves _⦋0⦌ :=
    functionSpaceVertexEquiv K spaces.{0} (SSet.const (spaces.ofKan (discreteKan Unit)))
  exact ⟨y, (SimplicialMap.isHFinal_iff_isFinal y).2
    (isFinal_functionSpace_const (isFinal_ofKan_discreteKan Unit))⟩

/-- Left adjoint reflector onto the full subcategory of final objects in
`presheaves (nerve (ULift.{0} (Fin 2)))` (HTT Example 5.2.7.10). -/
def fin2FinalPresheafReflector :
    fin2Presheaves ⟶ (fullSubcategory fin2Presheaves (hFinal fin2Presheaves) : SSet.{1}) :=
  (isReflectiveSubcategory_hFinal_of_exists_isHFinal exists_isHFinal_fin2Presheaves).choose

/-- **Control 5b (`isQuasicategoryLeftAdjoint_fin2FinalPresheafReflector`)**:
`fin2FinalPresheafReflector` is left adjoint to
`(fullSubcategory fin2Presheaves (hFinal fin2Presheaves)).ι`. -/
theorem isQuasicategoryLeftAdjoint_fin2FinalPresheafReflector :
    IsQuasicategoryLeftAdjoint fin2FinalPresheafReflector
      (fullSubcategory fin2Presheaves (hFinal fin2Presheaves)).ι :=
  (isReflectiveSubcategory_hFinal_of_exists_isHFinal exists_isHFinal_fin2Presheaves).choose_spec

private theorem nonempty_isTerminal_of_fullSubcategory_hFinal_eq_top {P : SSet.{1}}
    (hTop : fullSubcategory P (hFinal P) = ⊤) (w : P _⦋0⦌) :
    Nonempty (IsTerminal (SSet.HomotopyCategory.mk w)) := by
  have hwMem : w ∈ (fullSubcategory P (hFinal P)).obj (op ⦋0⦌) := hTop ▸ trivial
  have hwH : SimplicialMap.IsHFinal
      (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk w)) :=
    (mem_fullSubcategory_obj_zero (hFinal P) w).1 hwMem
  have hmk : SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk w) = w := rfl
  exact (hmk ▸ hwH).isTerminal_homotopyCategory

private theorem fullSubcategory_hFinal_ne_bot_of_exists {P : SSet.{1}}
    (h : ∃ y : P _⦋0⦌, SimplicialMap.IsHFinal y) :
    fullSubcategory P (hFinal P) ≠ ⊥ := by
  intro hBot
  obtain ⟨y, hy⟩ := h
  have hmk : SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk y) = y := rfl
  have hyMem : y ∈ (fullSubcategory P (hFinal P)).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero (hFinal P) y).2 (hmk.symm ▸ hy)
  rw [hBot] at hyMem
  exact hyMem

/-- **Control 5c (`fullSubcategory_hFinal_fin2Presheaves_ne_bot_and_ne_top`)**:
The reflective full subcategory `fullSubcategory fin2Presheaves (hFinal fin2Presheaves)` is both
nonempty (`≠ ⊥`) and genuinely proper (`≠ ⊤`, since the constant empty presheaf is not final). -/
theorem fullSubcategory_hFinal_fin2Presheaves_ne_bot_and_ne_top :
    fullSubcategory fin2Presheaves (hFinal fin2Presheaves) ≠ ⊥ ∧
      fullSubcategory fin2Presheaves (hFinal fin2Presheaves) ≠ ⊤ := by
  refine ⟨fullSubcategory_hFinal_ne_bot_of_exists exists_isHFinal_fin2Presheaves, fun hTop ↦ ?_⟩
  let K : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj (nerve Fin2Cat).op
  let k₀ : K _⦋0⦌ := ULift.up (CategoryTheory.nerveEquiv.symm (ULift.up (0 : Fin 2)))
  let wUnit : fin2Presheaves _⦋0⦌ :=
    functionSpaceVertexEquiv K spaces.{0} (SSet.const (spaces.ofKan (discreteKan Unit)))
  let wEmpty : fin2Presheaves _⦋0⦌ :=
    functionSpaceVertexEquiv K spaces.{0} (SSet.const (spaces.ofKan (discreteKan Empty)))
  obtain ⟨ht⟩ := nonempty_isTerminal_of_fullSubcategory_hFinal_eq_top hTop wEmpty
  let mor : SSet.HomotopyCategory.mk wUnit ⟶ SSet.HomotopyCategory.mk wEmpty :=
    ht.from (SSet.HomotopyCategory.mk wUnit)
  let evπ₀ := SSet.mapHomotopyCategory (evalAtVertex k₀ spaces.{0}) ⋙ spacesπ₀
  have hUnitVal : (evalAtVertex k₀ spaces.{0}).app (op ⦋0⦌) wUnit =
      spaces.ofKan (discreteKan Unit) :=
    evalAtVertex_app_functionSpaceVertexEquiv _ k₀
  have hEmptyVal : (evalAtVertex k₀ spaces.{0}).app (op ⦋0⦌) wEmpty =
      spaces.ofKan (discreteKan Empty) :=
    evalAtVertex_app_functionSpaceVertexEquiv _ k₀
  let ptUnit : evπ₀.obj (SSet.HomotopyCategory.mk wUnit) :=
    (discretePointEquiv hUnitVal).symm ()
  exact Empty.elim ((discretePointEquiv hEmptyVal) (evπ₀.map mor ptUnit))

/-- **Control 5d (`reflectivePresheafIntersectionOnTwoPoints`)**:
Instantiates `range_reflectivePresheafSheaves_eq_inf` on `TwoPoints` and the proper full reflective
subcategory `fullSubcategory fin2Presheaves (hFinal fin2Presheaves)` of
`presheaves (nerve (ULift.{0} (Fin 2)))`. -/
theorem reflectivePresheafIntersectionOnTwoPoints :
    let C := fullSubcategory fin2Presheaves (hFinal fin2Presheaves)
    Subcomplex.range
        ((sheavesOfSpace TwoPoints (C : SSet.{1})).ι ≫
          (ihom (nerve (Opens TwoPoints)ᵒᵖ)).map C.ι) =
      Subcomplex.range ((ihom (nerve (Opens TwoPoints)ᵒᵖ)).map C.ι) ⊓
        sheavesOfSpace TwoPoints fin2Presheaves :=
  range_reflectivePresheafSheaves_eq_inf TwoPoints (hFinal fin2Presheaves)
    isQuasicategoryLeftAdjoint_fin2FinalPresheafReflector

/-- **Control 5e (`reflectivePresheafSheavesIsoOnTwoPoints`)**:
Instantiates `reflectivePresheafSheavesIsoIntersection` on `TwoPoints` and the proper full
reflective subcategory `fullSubcategory fin2Presheaves (hFinal fin2Presheaves)`. -/
def reflectivePresheafSheavesIsoOnTwoPoints :
    let C := fullSubcategory fin2Presheaves (hFinal fin2Presheaves)
    (sheavesOfSpace TwoPoints (C : SSet.{1}) : SSet.{1}) ≅
      ((Subcomplex.range ((ihom (nerve (Opens TwoPoints)ᵒᵖ)).map C.ι) ⊓
          sheavesOfSpace TwoPoints fin2Presheaves :
        ((ihom (nerve (Opens TwoPoints)ᵒᵖ)).obj fin2Presheaves).Subcomplex) : SSet.{1}) :=
  reflectivePresheafSheavesIsoIntersection TwoPoints (hFinal fin2Presheaves)
    isQuasicategoryLeftAdjoint_fin2FinalPresheafReflector

/-- **Control 5f (`reflectivePresheafSheafCriterionOnTwoPoints`)**:
Instantiates `isSheaf_reflectivePresheafSubcategory_iff` on `TwoPoints` and the proper full
reflective subcategory `fullSubcategory fin2Presheaves (hFinal fin2Presheaves)`. -/
theorem reflectivePresheafSheafCriterionOnTwoPoints
    (F : nerve (Opens TwoPoints)ᵒᵖ ⟶
      (fullSubcategory fin2Presheaves (hFinal fin2Presheaves) : SSet.{1})) :
    IsSheaf F ↔
      ∀ d : (nerve Fin2Cat).op _⦋0⦌,
        IsSheaf (F ≫ (fullSubcategory fin2Presheaves (hFinal fin2Presheaves)).ι ≫
          evalAtVertex
            (ULift.up d : ((SSet.uliftFunctor.{1, 0}).obj (nerve Fin2Cat).op) _⦋0⦌)
            spaces.{0}) :=
  isSheaf_reflectivePresheafSubcategory_iff
    (fun V S _ ↦ small_nerve_posetSubBelow_of_small V S)
    (hFinal fin2Presheaves)
    isQuasicategoryLeftAdjoint_fin2FinalPresheafReflector F

end

end CoefficientSheafIntersectionExample
