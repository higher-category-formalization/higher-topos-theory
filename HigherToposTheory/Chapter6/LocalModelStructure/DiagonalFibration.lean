module

public import HigherToposTheory.Chapter6.LocalModelStructure.Assembly
public import HigherToposTheory.Chapter6.LocalModelStructure.LocallySurjectiveConverse
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension

/-!
# Fibrant diagonals and local boundary-lifting induction

For an injective fibration `p : E ⟶ B` between injective-bifibrant simplicial presheaves on a
small site `(C, J)`, the cotensor comparison along `∂Δ[1] ↪ Δ[1]`,
`fibrantDiagonal p : E^{Δ[1]} ⟶ E^{∂Δ[1]} ×_{B^{∂Δ[1]}} B^{Δ[1]}`,
is an injective fibration between injective-bifibrant simplicial presheaves that receives an
objectwise weak equivalence from the strict diagonal `E ⟶ E ×_B E`.

This module establishes the model-categorical and simplicial lifting halves of the diagonal
induction for `hconn` in HTT Proposition 6.5.2.14:

* `pointwise_fibration_of_injectiveFibration`, `pointwise_kanComplex_of_bifibrantFor`.
* `fibration_fibrantDiagonal`, `bifibrantFor_cotensorObj`,
  `bifibrantFor_fibrantDiagonalTarget`, `bifibrantFor_pullback_self`.
* `strictDiagonal_comp_diagTargetComp`, `diagramWeakEquivalences_constPathMap`,
  `diagramWeakEquivalences_diagTargetComp`: comparison square from `E ⟶ E ×_B E` to
  `fibrantDiagonal p` whose horizontal maps are objectwise weak equivalences.
* `hasLocalSimplicialLifts_fibrantDiagonal`: `HasLocalSimplicialLifts J p →
  HasLocalSimplicialLifts J (fibrantDiagonal p)`.
* `strictLiftSieve_succ_mem_of_fibrantDiagonal`: local `∂Δ[k] ↪ Δ[k]` lifts for
  `fibrantDiagonal p` imply local `∂Δ[k + 1] ↪ Δ[k + 1]` lifts for `p`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.LocalModelStructure

noncomputable section

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

/-! ### Pointwise Kan fibrations and Kan complexes from injective fibrancy -/

/-- Every injective fibration is a pointwise Kan fibration. -/
theorem pointwise_fibration_of_injectiveFibration
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {E B : Cᵒᵖ ⥤ SSet.{u}} {p : E ⟶ B} (hp : letI := I; Fibration p) (c : Cᵒᵖ) :
    Fibration (p.app c) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A D j hj
  let lan : SSet.{u} ⥤ (Cᵒᵖ ⥤ SSet.{u}) :=
    { obj := fun K ↦
        { obj := fun d ↦ ∐ fun (_ : c ⟶ d) ↦ K
          map := fun f ↦ Limits.Sigma.desc fun g ↦ Limits.Sigma.ι (fun _ : c ⟶ _ ↦ K) (g ≫ f)
          map_id := fun d ↦ by
            apply Limits.Sigma.hom_ext; intro g
            rw [colimit.ι_desc, Cofan.mk_ι_app, Category.comp_id, Category.comp_id]
          map_comp := fun f₁ f₂ ↦ by
            apply Limits.Sigma.hom_ext; intro g
            rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app,
              colimit.ι_desc, Cofan.mk_ι_app, Category.assoc] }
      map := fun α ↦
        { app := fun d ↦ Limits.Sigma.map fun (_ : c ⟶ d) ↦ α
          naturality := fun d₁ d₂ f ↦ by
            apply Limits.Sigma.hom_ext; intro g
            rw [Limits.Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc,
              Cofan.mk_ι_app, Limits.Sigma.ι_map] }
      map_id := fun K ↦ by
        apply NatTrans.ext; funext d; apply Limits.Sigma.hom_ext; intro g
        simp
      map_comp := fun α β ↦ by
        apply NatTrans.ext; funext d; apply Limits.Sigma.hom_ext; intro g
        simp }
  let adj : lan ⊣ (evaluation Cᵒᵖ SSet.{u}).obj c :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun K F ↦
          { toFun := fun φ ↦ Limits.Sigma.ι (fun _ : c ⟶ c ↦ K) (𝟙 c) ≫ φ.app c
            invFun := fun ψ ↦
              { app := fun d ↦ Limits.Sigma.desc fun g : c ⟶ d ↦ ψ ≫ F.map g
                naturality := fun d₁ d₂ f ↦ by
                  apply Limits.Sigma.hom_ext; intro g
                  change (Limits.Sigma.ι (fun _ : c ⟶ d₁ ↦ K) g ≫
                      Limits.Sigma.desc fun h : c ⟶ d₁ ↦
                        Limits.Sigma.ι (fun _ : c ⟶ d₂ ↦ K) (h ≫ f)) ≫
                      Limits.Sigma.desc (fun h : c ⟶ d₂ ↦ ψ ≫ F.map h) =
                    Limits.Sigma.ι (fun _ : c ⟶ d₁ ↦ K) g ≫
                      Limits.Sigma.desc (fun h : c ⟶ d₁ ↦ ψ ≫ F.map h) ≫ F.map f
                  simp only [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Category.assoc,
                    ← F.map_comp] }
            left_inv := fun φ ↦ by
              apply NatTrans.ext; funext d; apply Limits.Sigma.hom_ext; intro g
              change Limits.Sigma.ι (fun _ : c ⟶ d ↦ K) g ≫
                Limits.Sigma.desc (fun h : c ⟶ d ↦
                  (Limits.Sigma.ι (fun _ : c ⟶ c ↦ K) (𝟙 c) ≫ φ.app c) ≫ F.map h) =
                Limits.Sigma.ι (fun _ : c ⟶ d ↦ K) g ≫ φ.app d
              rw [colimit.ι_desc, Cofan.mk_ι_app, Category.assoc, ← φ.naturality g]
              change (Limits.Sigma.ι (fun _ : c ⟶ c ↦ K) (𝟙 c) ≫
                Limits.Sigma.desc fun h : c ⟶ c ↦ Limits.Sigma.ι (fun _ : c ⟶ d ↦ K) (h ≫ g)) ≫
                φ.app d = _
              rw [colimit.ι_desc, Cofan.mk_ι_app, Category.id_comp]
            right_inv := fun ψ ↦ by
              change Limits.Sigma.ι (fun _ : c ⟶ c ↦ K) (𝟙 c) ≫
                Limits.Sigma.desc (fun g : c ⟶ c ↦ ψ ≫ F.map g) = ψ
              simp }
        homEquiv_naturality_left_symm := fun {K₁ K₂ F} α ψ ↦ by
          apply NatTrans.ext; funext d; apply Limits.Sigma.hom_ext; intro g
          change Limits.Sigma.ι _ g ≫ Limits.Sigma.desc (fun h ↦ (α ≫ ψ) ≫ F.map h) =
            Limits.Sigma.ι _ g ≫ (Limits.Sigma.map fun _ ↦ α) ≫
              Limits.Sigma.desc (fun h ↦ ψ ≫ F.map h)
          rw [colimit.ι_desc, Cofan.mk_ι_app, Limits.Sigma.ι_map_assoc,
            colimit.ι_desc, Cofan.mk_ι_app, Category.assoc]
        homEquiv_naturality_right := fun {K F₁ F₂} φ ψ ↦ by
          change Limits.Sigma.ι _ (𝟙 c) ≫ φ.app c ≫ ψ.app c =
            (Limits.Sigma.ι _ (𝟙 c) ≫ φ.app c) ≫ ψ.app c
          rw [Category.assoc] }
  change HasLiftingProperty j (((evaluation Cᵒᵖ SSet.{u}).obj c).map p)
  rw [← adj.hasLiftingProperty_iff j p]
  have htriv : trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}) (lan.map j) := by
    have hja : anodyneExtensions j := MorphismProperty.le_llp_rlp _ _ hj
    have hjm : Mono j := anodyneExtensions_le_monomorphisms _ hja
    have hjc : Cofibration j := (cofibration_iff j).2 hjm
    have hjw : WeakEquivalence j :=
      (weakEquivalence_iff j).2
        ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 hja).2
    refine ⟨?_, ?_⟩
    · rw [hIcof, injectiveCofibrations_iff]
      intro d
      rw [cofibration_iff]
      change Mono (Limits.Sigma.map fun _ : c ⟶ d ↦ j)
      infer_instance
    · rw [hIw, diagramWeakEquivalences_iff]
      intro d
      change WeakEquivalence (Limits.Sigma.map fun _ : c ⟶ d ↦ j)
      have hcop : trivialCofibrations SSet.{u} (Limits.Sigma.map fun _ : c ⟶ d ↦ j) := by
        rw [← fibrations_llp SSet.{u}]
        intro X Y q hq
        have hlp_j : HasLiftingProperty j q :=
          ((trivialCofibrations_rlp SSet.{u}).symm ▸ hq) j
            ⟨(cofibration_iff j).1 hjc, (weakEquivalence_iff j).1 hjw⟩
        refine ⟨fun {f g} sq ↦ ⟨⟨?_⟩⟩⟩
        have hsq_k (k : c ⟶ d) : CommSq (Limits.Sigma.ι (fun _ : c ⟶ d ↦ A) k ≫ f) j q
            (Limits.Sigma.ι (fun _ : c ⟶ d ↦ D) k ≫ g) := ⟨by
          rw [Category.assoc, sq.w, Limits.Sigma.ι_map_assoc]⟩
        refine { l := Limits.Sigma.desc fun k ↦ (hsq_k k).lift, fac_left := ?_, fac_right := ?_ }
        · apply Limits.Sigma.hom_ext; intro k
          rw [Limits.Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_ι_app, (hsq_k k).fac_left]
        · apply Limits.Sigma.hom_ext; intro k
          rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, (hsq_k k).fac_right]
      exact (weakEquivalence_iff _).2 hcop.2
  exact ((trivialCofibrations_rlp (Cᵒᵖ ⥤ SSet.{u})).symm ▸ (fibration_iff p).1 hp) _ htriv

/-- Every injective-bifibrant presheaf is pointwise a Kan complex. -/
theorem pointwise_kanComplex_of_bifibrantFor
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) (c : Cᵒᵖ) :
    (F.obj c).KanComplex := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  have hfib : Fibration ((terminal.from F).app c) :=
    pointwise_fibration_of_injectiveFibration I hIcof hIw hF.2 c
  have hterm : IsTerminal ((⊤_ (Cᵒᵖ ⥤ SSet.{u})).obj c) :=
    terminalIsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj c) _
  have hkanTerm : ((⊤_ (Cᵒᵖ ⥤ SSet.{u})).obj c).KanComplex := by
    have : IsFibrant (Δ[0] : SSet.{u}) := ⟨by
      have h : terminal.from (Δ[0] : SSet.{u}) =
          (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom :=
        terminalIsTerminal.hom_ext _ _
      rw [h]
      exact (fibrations SSet.{u}).of_isIso _⟩
    let e := hterm.uniqueUpToIso (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u}))
    exact isFibrant_of_fibration e.hom
  exact isFibrant_of_fibration ((terminal.from F).app c)

/-! ### Cotensor comparison and fibrant diagonal -/

/-- The objectwise cotensor `F^K` of a simplicial presheaf `F` by a simplicial set `K`. -/
abbrev cotensorObj (K : SSet.{u}) (F : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  ((diagramCotensorBifunctor Cᵒᵖ).obj (op K)).obj F

/-- The pullback target `E^{∂Δ[1]} ×_{B^{∂Δ[1]}} B^{Δ[1]}` of the fibrant diagonal of `p : E ⟶ B`. -/
abbrev fibrantDiagonalTarget {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) : Cᵒᵖ ⥤ SSet.{u} :=
  (PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p).pt

/-- The fibrant diagonal `E^{Δ[1]} ⟶ E^{∂Δ[1]} ×_{B^{∂Δ[1]}} B^{Δ[1]}` of a morphism `p : E ⟶ B`. -/
abbrev fibrantDiagonal {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) :
    cotensorObj (Δ[1] : SSet.{u}) E ⟶ fibrantDiagonalTarget p :=
  (PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p).π

/-- For an injective fibration `p` and a monomorphism `j : K ⟶ L`, the cotensor comparison
`E^L ⟶ E^K ×_{B^K} B^L` is an injective fibration. -/
theorem fibration_cotensorComparison
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {K L : SSet.{u}} (j : K ⟶ L) [Mono j] {E B : Cᵒᵖ ⥤ SSet.{u}} {p : E ⟶ B}
    (hp : letI := I; Fibration p) :
    letI := I
    Fibration ((PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ) j p).π) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  have hCompat := isModelCompatible_injective I hIcof hIw
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  change HasLiftingProperty i ((diagramSimplicialTensorCotensor Cᵒᵖ).cotensorComparison j p)
  rw [← (diagramSimplicialTensorCotensor Cᵒᵖ).hasLiftingProperty_cotensorComparison]
  have htriv : trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})
      ((diagramSimplicialTensorCotensor Cᵒᵖ).pushoutProduct i j) :=
    hCompat.2 i j ((cofibration_iff i).2 hi.1) inferInstance (Or.inl ((weakEquivalence_iff i).2 hi.2))
  exact ((trivialCofibrations_rlp (Cᵒᵖ ⥤ SSet.{u})).symm ▸ (fibration_iff p).1 hp) _ htriv

/-- Cotensoring an injective fibration with any simplicial set `K` yields an injective fibration. -/
theorem fibration_cotensor_map
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (K : SSet.{u}) {E B : Cᵒᵖ ⥤ SSet.{u}} {p : E ⟶ B} (hp : letI := I; Fibration p) :
    letI := I
    Fibration (((diagramCotensorBifunctor Cᵒᵖ).obj (op K)).map p) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  have hCompat := isModelCompatible_injective I hIcof hIw
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  change HasLiftingProperty i (((diagramSimplicialTensorCotensor Cᵒᵖ).cotensor.obj (op K)).map p)
  rw [← ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorCotensor.adj K).hasLiftingProperty_iff]
  have htriv : trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})
      (((diagramTensorBifunctor Cᵒᵖ).flip.obj K).map i) := by
    have hpp := hCompat.2 i (initial.to K) ((cofibration_iff i).2 hi.1) inferInstance
      (Or.inl ((weakEquivalence_iff i).2 hi.2))
    let P := PushoutObjObj.ofHasPushout (diagramTensorBifunctor Cᵒᵖ) i (initial.to K)
    have : ((diagramTensorBifunctor Cᵒᵖ).obj X).IsLeftAdjoint :=
      ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorHom.adj X).isLeftAdjoint
    have : ((diagramTensorBifunctor Cᵒᵖ).obj Y).IsLeftAdjoint :=
      ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorHom.adj Y).isLeftAdjoint
    have hInitX : IsInitial (((diagramTensorBifunctor Cᵒᵖ).obj X).obj (⊥_ SSet.{u})) :=
      initialIsInitial.isInitialObj ((diagramTensorBifunctor Cᵒᵖ).obj X) _
    have hInitY : IsInitial (((diagramTensorBifunctor Cᵒᵖ).obj Y).obj (⊥_ SSet.{u})) :=
      initialIsInitial.isInitialObj ((diagramTensorBifunctor Cᵒᵖ).obj Y) _
    have hIso : IsIso P.inr := by
      have : IsIso ((((diagramTensorBifunctor Cᵒᵖ).map i).app (⊥_ SSet.{u}))) :=
        ⟨hInitY.to _, hInitX.hom_ext _ _, hInitY.hom_ext _ _⟩
      exact (MorphismProperty.isomorphisms (Cᵒᵖ ⥤ SSet.{u})).of_isPushout P.isPushout.flip
        inferInstance
    have hfac : (((diagramTensorBifunctor Cᵒᵖ).flip.obj K).map i) = P.inr ≫ P.ι :=
      P.inr_ι.symm
    rw [hfac]
    exact (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})).comp_mem _ _
      (MorphismProperty.of_isIso _ P.inr) hpp
  exact ((trivialCofibrations_rlp (Cᵒᵖ ⥤ SSet.{u})).symm ▸ (fibration_iff p).1 hp) _ htriv

/-- Cotensoring an injective-bifibrant presheaf with any `K` stays injective-bifibrant. -/
theorem bifibrantFor_cotensorObj
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (K : SSet.{u}) {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) :
    BifibrantFor I (cotensorObj K F) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  refine ⟨isCofibrant_of_injectiveCofibrations Cᵒᵖ hIcof _, ?_⟩
  have hfib : Fibration (((diagramCotensorBifunctor Cᵒᵖ).obj (op K)).map (terminal.from F)) :=
    fibration_cotensor_map I hIcof hIw K hF.2
  have : ((diagramCotensorBifunctor Cᵒᵖ).obj (op K)).IsRightAdjoint :=
    ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorCotensor.adj K).isRightAdjoint
  have hterm : IsTerminal (((diagramCotensorBifunctor Cᵒᵖ).obj (op K)).obj (⊤_ (Cᵒᵖ ⥤ SSet.{u}))) :=
    terminalIsTerminal.isTerminalObj ((diagramCotensorBifunctor Cᵒᵖ).obj (op K)) _
  have hfib' : Fibration (terminal.from (cotensorObj K F)) := by
    let e := hterm.uniqueUpToIso terminalIsTerminal
    have : terminal.from (cotensorObj K F) =
        ((diagramCotensorBifunctor Cᵒᵖ).obj (op K)).map (terminal.from F) ≫ e.hom :=
      terminalIsTerminal.hom_ext _ _
    rw [this]
    infer_instance
  exact ⟨(fibration_iff _).1 hfib'⟩

theorem fibration_fibrantDiagonal
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {E B : Cᵒᵖ ⥤ SSet.{u}} {p : E ⟶ B} (hp : letI := I; Fibration p) :
    letI := I
    Fibration (fibrantDiagonal p) :=
  fibration_cotensorComparison I hIcof hIw (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι hp

theorem bifibrantFor_fibrantDiagonalTarget
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {E B : Cᵒᵖ ⥤ SSet.{u}} (hB : BifibrantFor I B) {p : E ⟶ B} (hp : letI := I; Fibration p) :
    BifibrantFor I (fibrantDiagonalTarget p) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  refine ⟨isCofibrant_of_injectiveCofibrations Cᵒᵖ hIcof _, ?_⟩
  let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
  have hfibL : Fibration (((diagramCotensorBifunctor Cᵒᵖ).obj (op (∂Δ[1] : SSet.{u}))).map p) :=
    fibration_cotensor_map I hIcof hIw (∂Δ[1] : SSet.{u}) hp
  have hfibSnd : Fibration P.snd :=
    (fibration_iff _).2 ((fibrations (Cᵒᵖ ⥤ SSet.{u})).of_isPullback P.isPullback
      ((fibration_iff _).1 hfibL))
  have : IsFibrant (cotensorObj (Δ[1] : SSet.{u}) B) :=
    (bifibrantFor_cotensorObj I hIcof hIw (Δ[1] : SSet.{u}) hB).2
  exact isFibrant_of_fibration P.snd

theorem bifibrantFor_pullback_self
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) {p : E ⟶ B} (hp : letI := I; Fibration p) :
    BifibrantFor I (pullback p p) := by
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  refine ⟨isCofibrant_of_injectiveCofibrations Cᵒᵖ hIcof _, ?_⟩
  have hfibSnd : Fibration (pullback.snd p p) :=
    (fibration_iff _).2 ((fibrations (Cᵒᵖ ⥤ SSet.{u})).of_isPullback
      (IsPullback.of_hasPullback p p) ((fibration_iff _).1 hp))
  have : IsFibrant E := hE.2
  exact isFibrant_of_fibration (pullback.snd p p)

/-! ### Comparison square from the strict diagonal to the fibrant diagonal -/

/-- The constant-path map `X ⟶ X^{Δ[1]}` on simplicial sets. -/
def constPathMapSSet (X : SSet.{u}) : X ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X)

/-- The constant-path map `X ⟶ X^{Δ[1]}` on simplicial presheaves. -/
def constPathMap (X : Cᵒᵖ ⥤ SSet.{u}) : X ⟶ cotensorObj (Δ[1] : SSet.{u}) X where
  app c := constPathMapSSet (X.obj c)
  naturality c d f := by
    change X.map f ≫ constPathMapSSet (X.obj d) =
      constPathMapSSet (X.obj c) ≫ (ihom (Δ[1] : SSet.{u})).map (X.map f)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
    simp only [constPathMapSSet, MonoidalClosed.uncurry_curry, whiskerLeft_snd]

@[reassoc]
theorem constPathMap_naturality {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    f ≫ constPathMap Y =
      constPathMap X ≫ ((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[1] : SSet.{u}))).map f := by
  apply NatTrans.ext; funext c
  change f.app c ≫ constPathMapSSet (Y.obj c) =
    constPathMapSSet (X.obj c) ≫ (ihom (Δ[1] : SSet.{u})).map (f.app c)
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  simp only [constPathMapSSet, MonoidalClosed.uncurry_curry, whiskerLeft_snd]

/-- The evaluation of `X^{Δ[1]}` at vertex `0` (`stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]`). -/
private def evalZeroKan (X : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  CartesianMonoidalCategory.lift
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌))
    (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X)) ≫
  (ihom.ev (Δ[1] : SSet.{u})).app X

private theorem constPathMapSSet_evalZero (X : SSet.{u}) :
    constPathMapSSet X ≫ evalZeroKan X = 𝟙 X := by
  let c0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  change constPathMapSSet X ≫ lift (SSet.const c0) (𝟙 _) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X = 𝟙 X
  have h1 : constPathMapSSet X ≫ lift (SSet.const c0) (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X)) =
      lift (SSet.const c0) (𝟙 X) ≫ ((Δ[1] : SSet.{u}) ◁ constPathMapSSet X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, lift_snd, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc]
  change lift (SSet.const c0) (𝟙 X) ≫ MonoidalClosed.uncurry (constPathMapSSet X) = _
  rw [constPathMapSSet, MonoidalClosed.uncurry_curry, lift_snd]

/-- `constPathMap X` is an objectwise weak equivalence whenever `X` is pointwise a Kan complex. -/
theorem diagramWeakEquivalences_constPathMap {X : Cᵒᵖ ⥤ SSet.{u}}
    (hX : ∀ c, (X.obj c).KanComplex) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (constPathMap X) := by
  rw [diagramWeakEquivalences_iff]
  intro c
  let : (X.obj c).KanComplex := hX c
  have htriv : trivialFibrations SSet.{u} (evalZeroKan (X.obj c)) := by
    let e0 : (ihom (Δ[0] : SSet.{u})).obj (X.obj c) ≅ X.obj c :=
      { hom := CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          (ihom.ev (Δ[0] : SSet.{u})).app (X.obj c)
        inv := MonoidalClosed.curry (snd (Δ[0] : SSet.{u}) (X.obj c))
        hom_inv_id := by
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
          change ((Δ[0] : SSet.{u}) ◁ (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
            (ihom.ev (Δ[0] : SSet.{u})).app (X.obj c))) ≫ snd (Δ[0] : SSet.{u}) (X.obj c) =
            MonoidalClosed.uncurry (𝟙 ((ihom (Δ[0] : SSet.{u})).obj (X.obj c)))
          rw [MonoidalClosed.uncurry_id_eq_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
            whiskerLeft_snd, ← Category.assoc, whiskerLeft_snd]
          have hfst : snd (Δ[0] : SSet.{u}) ((ihom (Δ[0] : SSet.{u})).obj (X.obj c)) ≫
              lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) = 𝟙 _ := by
            apply CartesianMonoidalCategory.hom_ext
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp
          rw [hfst, Category.id_comp]
        inv_hom_id := by
          have h1 : MonoidalClosed.curry (snd (Δ[0] : SSet.{u}) (X.obj c)) ≫
              lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
              lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (X.obj c)) ≫
                ((Δ[0] : SSet.{u}) ◁ MonoidalClosed.curry (snd (Δ[0] : SSet.{u}) (X.obj c))) := by
            apply CartesianMonoidalCategory.hom_ext
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
                ← Category.assoc, lift_snd, Category.id_comp]
          rw [← Category.assoc, h1, Category.assoc]
          change lift _ (𝟙 (X.obj c)) ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry (snd (Δ[0] : SSet.{u}) (X.obj c))) = _
          rw [MonoidalClosed.uncurry_curry, lift_snd] }
    have hEq : evalZeroKan (X.obj c) =
        ((MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2))).app (X.obj c)) ≫ e0.hom := by
      dsimp only [evalZeroKan, e0]
      have h1 : ((MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2))).app (X.obj c)) ≫
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
            ((Δ[0] : SSet.{u}) ◁ (MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2))).app (X.obj c)) := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
            ← Category.assoc, lift_snd, Category.id_comp]
      have h2 : lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          ((stdSimplex.δ (1 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj (X.obj c)))) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌))
            (𝟙 _) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
          have h0 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_const]
            apply stdSimplex.obj₀Equiv.injective
            rw [Equiv.apply_symm_apply]
            rfl
          rw [h0, SSet.comp_const]
        · simp
      rw [← Category.assoc, h1, Category.assoc, ← MonoidalClosed.uncurry_eq,
        MonoidalClosed.uncurry_pre, ← Category.assoc, h2]
    rw [hEq]
    have htrivMap : trivialFibrations SSet.{u}
        ((MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2))).app (X.obj c)) := by
      rw [← cofibrations_rlp]
      intro A B i hi
      have hi_cof : Cofibration i := (cofibration_iff i).2 hi
      have hδ_triv : trivialCofibrations SSet.{u}
          (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
        have hanod : anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
          (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
            ⟨inferInstance, simplicialGeometricWeakEquivalences_stdSimplex _⟩
        have hc : Cofibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
          (cofibration_iff _).2 (inferInstance : Mono _)
        exact ⟨(cofibration_iff _).1 hc,
          ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 hanod).2⟩
      let P := PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
        (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) i
      have hP : trivialCofibrations SSet.{u} P.ι :=
        (kanQuillen_cartesian_pushoutProduct P ((cofibration_iff _).2 hδ_triv.1) hi_cof).2
          (Or.inl ((weakEquivalence_iff _).2 hδ_triv.2))
      refine ⟨fun {f g} sq ↦ ⟨⟨?_⟩⟩⟩
      let u : P.pt ⟶ X.obj c := P.isPushout.desc (MonoidalClosed.uncurry f)
        (MonoidalClosed.uncurry g) (by
          change (stdSimplex.δ (1 : Fin 2) ▷ A) ≫ MonoidalClosed.uncurry f =
            ((Δ[0] : SSet.{u}) ◁ i) ≫ MonoidalClosed.uncurry g
          rw [← MonoidalClosed.uncurry_pre_app, sq.w, MonoidalClosed.uncurry_natural_left])
      have hsqT : CommSq u P.ι (terminal.from (X.obj c)) (terminal.from _) :=
        ⟨terminalIsTerminal.hom_ext _ _⟩
      have hlp : HasLiftingProperty P.ι (terminal.from (X.obj c)) :=
        ((trivialCofibrations_rlp SSet.{u}).symm ▸
          (fibration_iff (terminal.from (X.obj c))).1 inferInstance) _ hP
      refine { l := MonoidalClosed.curry hsqT.lift, fac_left := ?_, fac_right := ?_ }
      · apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        have hfac := congrArg (P.inl ≫ ·) hsqT.fac_left
        rw [P.inl_ι_assoc] at hfac
        exact hfac.trans (P.isPushout.inl_desc _ _ _)
      · apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
        have hfac := congrArg (P.inr ≫ ·) hsqT.fac_left
        rw [P.inr_ι_assoc] at hfac
        exact hfac.trans (P.isPushout.inr_desc _ _ _)
    have : IsIso e0.hom := Iso.isIso_hom e0
    exact (trivialFibrations SSet.{u}).comp_mem _ _ htrivMap (MorphismProperty.of_isIso _ e0.hom)
  have : WeakEquivalence (evalZeroKan (X.obj c)) := (weakEquivalence_iff _).2 htriv.2
  change WeakEquivalence (constPathMapSSet (X.obj c))
  exact weakEquivalence_of_postcomp_of_fac (f := constPathMapSSet (X.obj c))
    (g := evalZeroKan (X.obj c)) (fg := 𝟙 (X.obj c)) (constPathMapSSet_evalZero (X.obj c))

/-- Every simplex of `∂Δ[1]` is constant (`0` or `1`). -/
private theorem boundaryOne_const {d : ℕ}
    (t : (∂Δ[1] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    t.1 i = t.1 0 := by
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range t.1).1 t.2
  have h1 : (t.1 i).val ≠ j.val := fun h ↦ hj ⟨i, Fin.ext h⟩
  have h2 : (t.1 0).val ≠ j.val := fun h ↦ hj ⟨0, Fin.ext h⟩
  have hi : (t.1 i).val < 2 := (t.1 i).isLt
  have h0 : (t.1 0).val < 2 := (t.1 0).isLt
  apply Fin.ext
  fin_cases j <;> omega

/-- Vertex `0` of `∂Δ[1]`. -/
def boundaryOneVertex0 : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
    intro n x hx
    rcases n with ⟨⟨d⟩⟩
    obtain ⟨y, rfl⟩ := hx
    refine (SSet.mem_boundary_iff_notMem_range _).2 ⟨1, ?_⟩
    rintro ⟨i, hi⟩
    have h0 : ((stdSimplex.δ (1 : Fin 2)).app (op ⦋d⦌) y) i = 0 := by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (y i) = 0
      rw [Fin.eq_zero (y i)]; decide
    exact absurd (h0.symm.trans hi) (by decide))

/-- Vertex `1` of `∂Δ[1]`. -/
def boundaryOneVertex1 : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
    intro n x hx
    rcases n with ⟨⟨d⟩⟩
    obtain ⟨y, rfl⟩ := hx
    refine (SSet.mem_boundary_iff_notMem_range _).2 ⟨0, ?_⟩
    rintro ⟨i, hi⟩
    have h1 : ((stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌) y) i = 1 := by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (y i) = 1
      rw [Fin.eq_zero (y i)]; decide
    exact absurd (h1.symm.trans hi) (by decide))

/-- Canonical map `X ⊗ X ⟶ X^{∂Δ[1]}` on simplicial sets sending `(x₀, x₁)` to the map
sending vertex `0 ↦ x₀` and vertex `1 ↦ x₁`. -/
def pairToBoundaryOneHom (X : SSet.{u}) : X ⊗ X ⟶ (ihom (∂Δ[1] : SSet.{u})).obj X :=
  MonoidalClosed.curry
    { app := fun n ↦
        match n with
        | Opposite.op ⟨_⟩ => TypeCat.ofHom fun p ↦
            if p.1.1 0 = 0 then p.2.1 else p.2.2
      naturality := fun {m n} f ↦ by
        rcases m with ⟨⟨dm⟩⟩; rcases n with ⟨⟨dn⟩⟩
        apply ConcreteCategory.hom_ext; rintro ⟨t, x₀, x₁⟩
        change (if t.1 (f.unop.toOrderHom 0) = 0 then X.map f x₀ else X.map f x₁) =
          X.map f (if t.1 0 = 0 then x₀ else x₁)
        have hconst : t.1 (f.unop.toOrderHom 0) = t.1 0 := boundaryOne_const t _
        rw [hconst]
        split_ifs <;> rfl }

/-- Inverse map `X^{∂Δ[1]} ⟶ X ⊗ X` evaluating at the two vertices `0` and `1` of `∂Δ[1]`. -/
def boundaryOneHomToPair (X : SSet.{u}) : (ihom (∂Δ[1] : SSet.{u})).obj X ⟶ X ⊗ X :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex0)) (𝟙 _) ≫
      (ihom.ev (∂Δ[1] : SSet.{u})).app X)
    (CartesianMonoidalCategory.lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex1)) (𝟙 _) ≫
      (ihom.ev (∂Δ[1] : SSet.{u})).app X)

/-- `X ⊗ X ≅ X^{∂Δ[1]}` naturally in `X : SSet.{u}`. -/
def pairIsoBoundaryOneHom (X : SSet.{u}) : X ⊗ X ≅ (ihom (∂Δ[1] : SSet.{u})).obj X where
  hom := pairToBoundaryOneHom X
  inv := boundaryOneHomToPair X
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, boundaryOneHomToPair, lift_fst, Category.id_comp]
      have h1 : pairToBoundaryOneHom X ≫
          lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex0)) (𝟙 _) =
          lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex0)) (𝟙 (X ⊗ X)) ≫
            ((∂Δ[1] : SSet.{u}) ◁ pairToBoundaryOneHom X) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
            ← Category.assoc, lift_snd, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc]
      change lift _ (𝟙 (X ⊗ X)) ≫
        MonoidalClosed.uncurry (pairToBoundaryOneHom X) = fst X X
      rw [pairToBoundaryOneHom, MonoidalClosed.uncurry_curry]
      ext n ⟨x₀, x₁⟩
      rcases n with ⟨⟨d⟩⟩
      change (if (0 : Fin 2) = 0 then x₀ else x₁) = x₀
      simp
    · rw [Category.assoc, boundaryOneHomToPair, lift_snd, Category.id_comp]
      have h1 : pairToBoundaryOneHom X ≫
          lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex1)) (𝟙 _) =
          lift (SSet.const (SSet.yonedaEquiv boundaryOneVertex1)) (𝟙 (X ⊗ X)) ≫
            ((∂Δ[1] : SSet.{u}) ◁ pairToBoundaryOneHom X) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, whiskerLeft_fst, SSet.comp_const]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
            ← Category.assoc, lift_snd, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc]
      change lift _ (𝟙 (X ⊗ X)) ≫
        MonoidalClosed.uncurry (pairToBoundaryOneHom X) = snd X X
      rw [pairToBoundaryOneHom, MonoidalClosed.uncurry_curry]
      ext n ⟨x₀, x₁⟩
      rcases n with ⟨⟨d⟩⟩
      change (if (1 : Fin 2) = 0 then x₀ else x₁) = x₁
      simp
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, pairToBoundaryOneHom, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev]
    ext n ⟨t, f⟩
    rcases n with ⟨⟨d⟩⟩
    change (if t.1 0 = 0 then
        ((ihom.ev (∂Δ[1] : SSet.{u})).app X).app (op ⦋d⦌)
          ((SSet.const (SSet.yonedaEquiv boundaryOneVertex0)).app (op ⦋d⦌) f, f)
      else
        ((ihom.ev (∂Δ[1] : SSet.{u})).app X).app (op ⦋d⦌)
          ((SSet.const (SSet.yonedaEquiv boundaryOneVertex1)).app (op ⦋d⦌) f, f)) =
      ((ihom.ev (∂Δ[1] : SSet.{u})).app X).app (op ⦋d⦌) (t, f)
    have ht0 : t.1 0 = 0 →
        t = (SSet.const (SSet.yonedaEquiv boundaryOneVertex0)).app (op ⦋d⦌) f := fun h ↦ by
      apply Subtype.ext; apply SSet.stdSimplex.ext; intro i
      exact (boundaryOne_const t i).trans h
    have ht1 : t.1 0 ≠ 0 →
        t = (SSet.const (SSet.yonedaEquiv boundaryOneVertex1)).app (op ⦋d⦌) f := fun h ↦ by
      apply Subtype.ext; apply SSet.stdSimplex.ext; intro i
      exact (boundaryOne_const t i).trans (Fin.eq_one_of_ne_zero _ h)
    split_ifs with h
    · rw [← ht0 h]
    · rw [← ht1 h]

theorem pairToBoundaryOneHom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (f ⊗ₘ f) ≫ pairToBoundaryOneHom Y =
      pairToBoundaryOneHom X ≫ (ihom (∂Δ[1] : SSet.{u})).map f := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  simp only [pairToBoundaryOneHom, MonoidalClosed.uncurry_curry]
  ext n ⟨t, x₀, x₁⟩
  rcases n with ⟨⟨d⟩⟩
  change (if t.1 0 = 0 then f.app (op ⦋d⦌) x₀ else f.app (op ⦋d⦌) x₁) =
    f.app (op ⦋d⦌) (if t.1 0 = 0 then x₀ else x₁)
  split_ifs <;> rfl

/-- The natural comparison map `pullback p p ⟶ fibrantDiagonalTarget p`. -/
def diagTargetComp {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) :
    pullback p p ⟶ fibrantDiagonalTarget p :=
  let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
  P.isPullback.lift
    { app := fun c ↦ CartesianMonoidalCategory.lift ((pullback.fst p p).app c)
        ((pullback.snd p p).app c) ≫ pairToBoundaryOneHom (E.obj c)
      naturality := fun c d f ↦ by
        change (pullback p p).map f ≫
            CartesianMonoidalCategory.lift ((pullback.fst p p).app d) ((pullback.snd p p).app d) ≫
            pairToBoundaryOneHom (E.obj d) =
          (CartesianMonoidalCategory.lift ((pullback.fst p p).app c) ((pullback.snd p p).app c) ≫
            pairToBoundaryOneHom (E.obj c)) ≫ (ihom (∂Δ[1] : SSet.{u})).map (E.map f)
        have hnat : CartesianMonoidalCategory.lift ((pullback.fst p p).app c)
              ((pullback.snd p p).app c) ≫ (E.map f ⊗ₘ E.map f) =
            (pullback p p).map f ≫
              CartesianMonoidalCategory.lift ((pullback.fst p p).app d)
                ((pullback.snd p p).app d) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [(pullback.fst p p).naturality f]
          · simp [(pullback.snd p p).naturality f]
        rw [← Category.assoc, ← hnat, Category.assoc, pairToBoundaryOneHom_naturality,
          Category.assoc] }
    (pullback.fst p p ≫ p ≫ constPathMap B)
    (by
      apply NatTrans.ext; funext c
      change (CartesianMonoidalCategory.lift ((pullback.fst p p).app c) ((pullback.snd p p).app c) ≫
          pairToBoundaryOneHom (E.obj c)) ≫ (ihom (∂Δ[1] : SSet.{u})).map (p.app c) =
        ((pullback.fst p p).app c ≫ p.app c ≫ constPathMapSSet (B.obj c)) ≫
          (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (B.obj c)
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
        pairToBoundaryOneHom, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left, constPathMapSSet, MonoidalClosed.uncurry_curry]
      ext n ⟨t, x⟩
      rcases n with ⟨⟨d⟩⟩
      change (p.app c).app (op ⦋d⦌) (if t.1 0 = 0 then
            ((pullback.fst p p).app c).app (op ⦋d⦌) x
          else
            ((pullback.snd p p).app c).app (op ⦋d⦌) x) =
        (p.app c).app (op ⦋d⦌) (((pullback.fst p p).app c).app (op ⦋d⦌) x)
      split_ifs
      · rfl
      · exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app (pullback.condition (f := p) (g := p)) c)
            (op ⦋d⦌)) x).symm)

/-- Commutative comparison square from the strict diagonal `δ : E ⟶ E ×_B E` to
`fibrantDiagonal p : E^{Δ[1]} ⟶ fibrantDiagonalTarget p`. -/
theorem strictDiagonal_comp_diagTargetComp {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) :
    pullback.lift (𝟙 E) (𝟙 E) rfl ≫ diagTargetComp p =
      constPathMap E ≫ fibrantDiagonal p := by
  let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
  apply P.isPullback.hom_ext
  · rw [Category.assoc, diagTargetComp, P.isPullback.lift_fst, Category.assoc, P.π_fst]
    apply NatTrans.ext; funext c
    change (pullback.lift (𝟙 E) (𝟙 E) rfl).app c ≫
        CartesianMonoidalCategory.lift ((pullback.fst p p).app c) ((pullback.snd p p).app c) ≫
        pairToBoundaryOneHom (E.obj c) =
      constPathMapSSet (E.obj c) ≫
        (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (E.obj c)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      pairToBoundaryOneHom, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_pre_app, constPathMapSSet, MonoidalClosed.uncurry_curry]
    ext n ⟨t, x⟩
    rcases n with ⟨⟨d⟩⟩
    change (if t.1 0 = 0 then
        ((pullback.fst p p).app c).app (op ⦋d⦌) (((pullback.lift (𝟙 E) (𝟙 E) rfl).app c).app (op ⦋d⦌) x)
      else
        ((pullback.snd p p).app c).app (op ⦋d⦌) (((pullback.lift (𝟙 E) (𝟙 E) rfl).app c).app (op ⦋d⦌) x)) = x
    split_ifs
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (pullback.lift_fst (f := p) (g := p) (𝟙 E) (𝟙 E) rfl) c) (op ⦋d⦌)) x
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (pullback.lift_snd (f := p) (g := p) (𝟙 E) (𝟙 E) rfl) c) (op ⦋d⦌)) x
  · rw [Category.assoc, diagTargetComp, P.isPullback.lift_snd, Category.assoc, P.π_snd,
      ← Category.assoc, pullback.lift_fst, Category.id_comp, constPathMap_naturality]

/-- `diagTargetComp p : pullback p p ⟶ fibrantDiagonalTarget p` is an objectwise weak equivalence
for every pointwise Kan fibration `p` between pointwise Kan complexes. -/
theorem diagramWeakEquivalences_diagTargetComp {E B : Cᵒᵖ ⥤ SSet.{u}}
    (hB : ∀ c, (B.obj c).KanComplex) {p : E ⟶ B} (hp : ∀ c, Fibration (p.app c)) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (diagTargetComp p) := by
  rw [diagramWeakEquivalences_iff]
  intro c
  let : (B.obj c).KanComplex := hB c
  let : Fibration (p.app c) := hp c
  let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
  have hPb_c : IsPullback ((diagTargetComp p).app c) ((pullback.fst p p ≫ p).app c)
      (P.snd.app c) (constPathMapSSet (B.obj c)) := by
    have hP_eval : IsPullback (P.fst.app c) (P.snd.app c)
        ((ihom (∂Δ[1] : SSet.{u})).map (p.app c))
        ((MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (B.obj c)) :=
      P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj c)
    have hOuter : IsPullback
        (CartesianMonoidalCategory.lift ((pullback.fst p p).app c) ((pullback.snd p p).app c) ≫
          pairToBoundaryOneHom (E.obj c))
        ((pullback.fst p p ≫ p).app c)
        ((ihom (∂Δ[1] : SSet.{u})).map (p.app c))
        (constPathMapSSet (B.obj c) ≫
          (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (B.obj c)) := by
      have hBdiag : constPathMapSSet (B.obj c) ≫
          (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (B.obj c) =
          CartesianMonoidalCategory.lift (𝟙 (B.obj c)) (𝟙 (B.obj c)) ≫
            pairToBoundaryOneHom (B.obj c) := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, constPathMapSSet, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_natural_left, pairToBoundaryOneHom, MonoidalClosed.uncurry_curry]
        ext n ⟨t, x⟩
        rcases n with ⟨⟨d⟩⟩
        change x = if t.1 0 = 0 then x else x
        split_ifs <;> rfl
      have hSqE : IsPullback ((pullback.fst p p).app c) ((pullback.snd p p).app c)
          (p.app c) (p.app c) :=
        (IsPullback.of_hasPullback p p).map ((evaluation Cᵒᵖ SSet.{u}).obj c)
      have hProd_w : CartesianMonoidalCategory.lift ((pullback.fst p p).app c)
            ((pullback.snd p p).app c) ≫ (p.app c ⊗ₘ p.app c) =
          ((pullback.fst p p ≫ p).app c) ≫
            CartesianMonoidalCategory.lift (𝟙 (B.obj c)) (𝟙 (B.obj c)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [NatTrans.congr_app (pullback.condition (f := p) (g := p)) c]
      have hProd : IsPullback
          (CartesianMonoidalCategory.lift ((pullback.fst p p).app c) ((pullback.snd p p).app c))
          ((pullback.fst p p ≫ p).app c)
          (p.app c ⊗ₘ p.app c)
          (CartesianMonoidalCategory.lift (𝟙 (B.obj c)) (𝟙 (B.obj c))) := by
        refine IsPullback.of_isLimit
          (c := PullbackCone.mk _ _ hProd_w)
          (PullbackCone.isLimitAux' _ fun s ↦ ?_)
        refine ⟨hSqE.lift (s.fst ≫ fst _ _) (s.fst ≫ snd _ _) ?_, ?_, ?_, ?_⟩
        · have h1 := congrArg (· ≫ fst _ _) s.condition
          have h2 := congrArg (· ≫ snd _ _) s.condition
          simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd,
            Category.comp_id] at h1 h2
          exact h1.trans h2.symm
        · apply CartesianMonoidalCategory.hom_ext
          · simp [hSqE.lift_fst]
          · simp [hSqE.lift_snd]
        · change hSqE.lift (s.fst ≫ fst _ _) (s.fst ≫ snd _ _) _ ≫
            ((pullback.fst p p).app c ≫ p.app c) = s.snd
          rw [← Category.assoc, hSqE.lift_fst]
          have h1 := congrArg (· ≫ fst _ _) s.condition
          simpa only [Category.assoc, tensorHom_fst, lift_fst, Category.comp_id] using h1
        · intro m hm₁ _
          apply hSqE.hom_ext
          · rw [hSqE.lift_fst, ← hm₁, Category.assoc]
            simp
          · rw [hSqE.lift_snd, ← hm₁, Category.assoc]
            simp
      rw [hBdiag]
      refine IsPullback.of_iso hProd (Iso.refl _) (pairIsoBoundaryOneHom (E.obj c)) (Iso.refl _)
        (pairIsoBoundaryOneHom (B.obj c)) (by simp [pairIsoBoundaryOneHom]) (by simp)
        (by simp [pairIsoBoundaryOneHom, pairToBoundaryOneHom_naturality])
        (by simp [pairIsoBoundaryOneHom])
    have hcomp1 : (diagTargetComp p).app c ≫ P.fst.app c =
        CartesianMonoidalCategory.lift ((pullback.fst p p).app c) ((pullback.snd p p).app c) ≫
          pairToBoundaryOneHom (E.obj c) := by
      unfold diagTargetComp
      exact NatTrans.congr_app (P.isPullback.lift_fst _ _ _) c
    have hcomp2 : (diagTargetComp p).app c ≫ P.snd.app c =
        (pullback.fst p p ≫ p).app c ≫ constPathMapSSet (B.obj c) := by
      unfold diagTargetComp
      exact NatTrans.congr_app (P.isPullback.lift_snd _ _ _) c
    exact IsPullback.of_right (hcomp1.symm ▸ hOuter) hcomp2 hP_eval
  have hfib_prod : Fibration (p.app c ⊗ₘ p.app c) := by
    have hp1 : Fibration (p.app c ▷ E.obj c) := by
      have hpb : IsPullback (p.app c ▷ E.obj c) (fst (E.obj c) (E.obj c))
          (fst (B.obj c) (E.obj c)) (p.app c) := by
        refine IsPullback.of_isLimit
          (c := PullbackCone.mk _ _ (by simp))
          (PullbackCone.isLimitAux' _ fun s ↦ ?_)
        refine ⟨CartesianMonoidalCategory.lift s.snd (s.fst ≫ snd _ _), ?_, by simp, fun hm₁ hm₂ ↦ ?_⟩
        · apply CartesianMonoidalCategory.hom_ext
          · simp [s.condition]
          · simp
        · dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm₁ hm₂
          apply CartesianMonoidalCategory.hom_ext
          · simpa only [lift_fst] using hm₂
          · simpa only [lift_snd, Category.assoc, whiskerRight_snd] using
              congrArg (· ≫ snd _ _) hm₁
      exact (fibration_iff _).2 ((fibrations SSet.{u}).of_isPullback hpb.flip
        ((fibration_iff _).1 (hp c)))
    have hp2 : Fibration (B.obj c ◁ p.app c) := by
      have hpb : IsPullback (B.obj c ◁ p.app c) (snd (B.obj c) (E.obj c))
          (snd (B.obj c) (B.obj c)) (p.app c) := by
        refine IsPullback.of_isLimit
          (c := PullbackCone.mk _ _ (by simp))
          (PullbackCone.isLimitAux' _ fun s ↦ ?_)
        refine ⟨CartesianMonoidalCategory.lift (s.fst ≫ fst _ _) s.snd, ?_, by simp, fun hm₁ hm₂ ↦ ?_⟩
        · apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [s.condition]
        · dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm₁ hm₂
          apply CartesianMonoidalCategory.hom_ext
          · simpa only [lift_fst, Category.assoc, whiskerLeft_fst] using
              congrArg (· ≫ fst _ _) hm₁
          · simpa only [lift_snd] using hm₂
      exact (fibration_iff _).2 ((fibrations SSet.{u}).of_isPullback hpb.flip
        ((fibration_iff _).1 (hp c)))
    have hfac : (p.app c ⊗ₘ p.app c) = (p.app c ▷ E.obj c) ≫ (B.obj c ◁ p.app c) :=
      tensorHom_def' _ _
    rw [hfac]
    infer_instance
  have hfib_ihom : Fibration ((ihom (∂Δ[1] : SSet.{u})).map (p.app c)) := by
    have hMap : (ihom (∂Δ[1] : SSet.{u})).map (p.app c) =
        (pairIsoBoundaryOneHom (E.obj c)).inv ≫ (p.app c ⊗ₘ p.app c) ≫
          (pairIsoBoundaryOneHom (B.obj c)).hom := by
      rw [Iso.eq_inv_comp]
      exact (pairToBoundaryOneHom_naturality (p.app c)).symm
    rw [hMap]
    infer_instance
  have hfib_snd : Fibration (P.snd.app c) :=
    (fibration_iff _).2 ((fibrations SSet.{u}).of_isPullback
      (P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj c))
      ((fibration_iff _).1 hfib_ihom))
  have hweq_B : WeakEquivalence (constPathMapSSet (B.obj c)) :=
    (diagramWeakEquivalences_iff _).1 (diagramWeakEquivalences_constPathMap hB) c
  exact (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper hPb_c.flip hfib_snd hweq_B

/-! ### Forward lifting lemma: local simplicial lifts pass to `fibrantDiagonal` -/

/-- If `p : E ⟶ B` has local simplicial boundary lifts, then so does `fibrantDiagonal p`. -/
theorem hasLocalSimplicialLifts_fibrantDiagonal (J : GrothendieckTopology C)
    {E B : Cᵒᵖ ⥤ SSet.{u}} {p : E ⟶ B} (hp : HasLocalSimplicialLifts J p) :
    HasLocalSimplicialLifts J (fibrantDiagonal p) := by
  intro c r u v hsq
  let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
  let Q := PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι
  have hQ_mono : Mono Q.ι :=
    (cofibration_iff _).1 (kanQuillen_cartesian_pushoutProduct Q
      ((cofibration_iff _).2 (inferInstance : Mono _))
      ((cofibration_iff _).2 (inferInstance : Mono _))).1
  have hdim : (((curriedTensor SSet.{u}).obj (Δ[1] : SSet.{u})).obj (Δ[r] : SSet.{u})).HasDimensionLT
      (r + 2) :=
    SSet.hasDimensionLT_prod (Δ[1] : SSet.{u}) (Δ[r] : SSet.{u}) 2 (r + 1) (r + 2) (by omega)
  have hfin : ∀ m < r + 2, Finite (((Δ[1] : SSet.{u}) ⊗ Δ[r]) _⦋m⦌) := fun m _ ↦
    inferInstanceAs (Finite ((Δ[1] : SSet.{u}) _⦋m⦌ × (Δ[r] : SSet.{u}) _⦋m⦌))
  let u' : (∂Δ[r] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (E.obj (op c)) := u
  let v₁ : (Δ[r] : SSet.{u}) ⟶ (ihom (∂Δ[1] : SSet.{u})).obj (E.obj (op c)) :=
    v ≫ P.fst.app (op c)
  let v₂ : (Δ[r] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (B.obj (op c)) :=
    v ≫ P.snd.app (op c)
  have hcomp_v₁ : (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι ≫ v₁ =
      u' ≫ (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (E.obj (op c)) := by
    change ((∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι ≫ v) ≫ P.fst.app (op c) = _
    rw [hsq, Category.assoc]
    exact congrArg (u ≫ ·) (NatTrans.congr_app P.π_fst (op c))
  have hcomp_v₂ : (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι ≫ v₂ =
      u' ≫ (ihom (Δ[1] : SSet.{u})).map (p.app (op c)) := by
    change ((∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι ≫ v) ≫ P.snd.app (op c) = _
    rw [hsq, Category.assoc]
    exact congrArg (u ≫ ·) (NatTrans.congr_app P.π_snd (op c))
  have hcompat_v : v₁ ≫ (ihom (∂Δ[1] : SSet.{u})).map (p.app (op c)) =
      v₂ ≫ (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (B.obj (op c)) := by
    change (v ≫ P.fst.app (op c)) ≫ _ = (v ≫ P.snd.app (op c)) ≫ _
    rw [Category.assoc, Category.assoc]
    exact congrArg (v ≫ ·) (NatTrans.congr_app P.isPullback.w (op c))
  let u_box : Q.pt ⟶ E.obj (op c) :=
    Q.isPushout.desc (MonoidalClosed.uncurry u') (MonoidalClosed.uncurry v₁) (by
      change ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (∂Δ[r] : SSet.{u})) ≫
          MonoidalClosed.uncurry u' =
        ((∂Δ[1] : SSet.{u}) ◁ (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι) ≫
          MonoidalClosed.uncurry v₁
      rw [← MonoidalClosed.uncurry_pre_app, ← hcomp_v₁, MonoidalClosed.uncurry_natural_left])
  let v_box : (Δ[1] : SSet.{u}) ⊗ Δ[r] ⟶ B.obj (op c) := MonoidalClosed.uncurry v₂
  have hsq_box : Q.ι ≫ v_box = u_box ≫ p.app (op c) := by
    apply Q.isPushout.hom_ext
    · rw [Q.inl_ι_assoc, Q.isPushout.inl_desc_assoc]
      change ((Δ[1] : SSet.{u}) ◁ (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι) ≫
          MonoidalClosed.uncurry v₂ =
        MonoidalClosed.uncurry u' ≫ p.app (op c)
      rw [← MonoidalClosed.uncurry_natural_left, hcomp_v₂, MonoidalClosed.uncurry_natural_right]
    · rw [Q.inr_ι_assoc, Q.isPushout.inr_desc_assoc]
      change ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[r]) ≫
          MonoidalClosed.uncurry v₂ =
        MonoidalClosed.uncurry v₁ ≫ p.app (op c)
      rw [← MonoidalClosed.uncurry_pre_app, ← hcompat_v, MonoidalClosed.uncurry_natural_right]
  have hS := HasLocalSimplicialLifts.hasLocalLifts_of_finite_mono J hp Q.ι hfin c u_box v_box hsq_box
  refine J.superset_covering ?_ hS
  intro d g ⟨H, hH₁, hH₂⟩
  let l : (Δ[r] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (E.obj (op d)) := MonoidalClosed.curry H
  refine ⟨l, ?_, ?_⟩
  · change (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι ≫ l =
      u' ≫ (ihom (Δ[1] : SSet.{u})).map (E.map g.op)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_right]
    have hfac := congrArg (Q.inl ≫ ·) hH₁
    rw [Q.inl_ι_assoc, Q.isPushout.inl_desc_assoc] at hfac
    exact hfac
  · apply (P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj (op d))).hom_ext
    · change (l ≫ (fibrantDiagonal p).app (op d)) ≫ P.fst.app (op d) =
        (v ≫ P.pt.map g.op) ≫ P.fst.app (op d)
      rw [Category.assoc,
        show (fibrantDiagonal p).app (op d) ≫ P.fst.app (op d) =
          (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (E.obj (op d)) from
            NatTrans.congr_app P.π_fst (op d),
        Category.assoc, P.fst.naturality g.op, ← Category.assoc]
      change l ≫ (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (E.obj (op d)) =
        v₁ ≫ (ihom (∂Δ[1] : SSet.{u})).map (E.map g.op)
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_right]
      have hfac := congrArg (Q.inr ≫ ·) hH₁
      rw [Q.inr_ι_assoc, Q.isPushout.inr_desc_assoc] at hfac
      exact hfac
    · change (l ≫ (fibrantDiagonal p).app (op d)) ≫ P.snd.app (op d) =
        (v ≫ P.pt.map g.op) ≫ P.snd.app (op d)
      rw [Category.assoc,
        show (fibrantDiagonal p).app (op d) ≫ P.snd.app (op d) =
          (ihom (Δ[1] : SSet.{u})).map (p.app (op d)) from NatTrans.congr_app P.π_snd (op d),
        Category.assoc, P.snd.naturality g.op, ← Category.assoc]
      change l ≫ (ihom (Δ[1] : SSet.{u})).map (p.app (op d)) =
        v₂ ≫ (ihom (Δ[1] : SSet.{u})).map (B.map g.op)
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_right]
      exact hH₂

/-! ### Backward lifting lemma: local `∂Δ[k]` lifts of `fibrantDiagonal p` imply local `∂Δ[k + 1]` lifts of `p` -/

/-- The 0-th face inclusion `Δ[k] ⟶ ∂Δ[k + 1]`. -/
private def boundaryFaceZero (k : ℕ) : (Δ[k] : SSet.{u}) ⟶ (∂Δ[k + 1] : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ (0 : Fin (k + 2))) (by
    intro n x hx
    rcases n with ⟨⟨d⟩⟩
    obtain ⟨y, rfl⟩ := hx
    refine (SSet.mem_boundary_iff_notMem_range _).2 ⟨0, ?_⟩
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero (y i) hi)

/-- Any simplex `s` of `Δ[k + 1]` whose image misses `0` factors uniquely through `δ 0 : Δ[k] ⟶ Δ[k + 1]`. -/
private def liftFaceZero {k d : ℕ}
    (s : (Δ[k + 1] : SSet.{u}) _⦋d⦌) (h0 : (0 : Fin (k + 2)) ∉ Set.range s) :
    (Δ[k] : SSet.{u}) _⦋d⦌ :=
  stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦ (s i).pred fun hi ↦ h0 ⟨i, hi⟩,
       fun i j hij ↦ by
         have h : s i ≤ s j := (stdSimplex.asOrderHom s).monotone hij
         rw [← Fin.succ_le_succ_iff, Fin.succ_pred, Fin.succ_pred]
         exact h⟩)

private theorem liftFaceZero_δ_zero {k d : ℕ}
    (s : (Δ[k + 1] : SSet.{u}) _⦋d⦌) (h0 : (0 : Fin (k + 2)) ∉ Set.range s) :
    (stdSimplex.δ (0 : Fin (k + 2))).app (op ⦋d⦌) (liftFaceZero s h0) = s := by
  apply SSet.stdSimplex.ext; intro i
  exact Fin.succ_pred (s i) (fun hi ↦ h0 ⟨i, hi⟩)

private theorem liftFaceZero_naturality {k dm dn : ℕ} (f : (op ⦋dm⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋dn⦌)
    (s : (Δ[k + 1] : SSet.{u}) _⦋dm⦌) (h0 : (0 : Fin (k + 2)) ∉ Set.range s)
    (h0' : (0 : Fin (k + 2)) ∉ Set.range ((Δ[k + 1] : SSet.{u}).map f s)) :
    (Δ[k] : SSet.{u}).map f (liftFaceZero s h0) =
      liftFaceZero ((Δ[k + 1] : SSet.{u}).map f s) h0' := by
  apply SSet.stdSimplex.ext; intro i
  rfl

/-- Inclusion `Λ[k + 1, 0] ⟶ ∂Δ[k + 1]`. -/
private def hornZeroToBoundary (k : ℕ) :
    (horn (k + 1) (0 : Fin (k + 2)) : SSet.{u}) ⟶ (∂Δ[k + 1] : SSet.{u}) :=
  Subcomplex.homOfLE (by
    intro n s hs
    rcases n with ⟨⟨d⟩⟩
    obtain ⟨j, _, hj⟩ := (SSet.mem_horn_iff_notMem_range s 0).1 hs
    exact (SSet.mem_boundary_iff_notMem_range s).2 ⟨j, hj⟩)

/-- **Inductive lifting step via the fibrant diagonal.** If `p : E ⟶ B` is a pointwise Kan
fibration and `fibrantDiagonal p` has local `∂Δ[k] ↪ Δ[k]` lifts, then `p` has local
`∂Δ[k + 1] ↪ Δ[k + 1]` lifts. -/
theorem strictLiftSieve_succ_mem_of_fibrantDiagonal (J : GrothendieckTopology C)
    {E B : Cᵒᵖ ⥤ SSet.{u}} {p : E ⟶ B} (hp : ∀ c, Fibration (p.app c)) (k : ℕ)
    (hdiag : ∀ (c : C)
      (u : (∂Δ[k] : SSet.{u}) ⟶ (cotensorObj (Δ[1] : SSet.{u}) E).obj (op c))
      (v : (Δ[k] : SSet.{u}) ⟶ (fibrantDiagonalTarget p).obj (op c)),
      (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v = u ≫ (fibrantDiagonal p).app (op c) →
      strictLiftSieve (fibrantDiagonal p) u v ∈ J c) :
    ∀ (c : C) (u : (∂Δ[k + 1] : SSet.{u}) ⟶ E.obj (op c))
      (v : (Δ[k + 1] : SSet.{u}) ⟶ B.obj (op c)),
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ v = u ≫ p.app (op c) →
      strictLiftSieve p u v ∈ J c := by
  intro c u v hsq
  let : Fibration (p.app (op c)) := hp (op c)
  -- Step 1: Fill the horn `Λ[k + 1, 0] ↪ Δ[k + 1]` against the Kan fibration `p.app (op c)`.
  have hHorn_anod : anodyneExtensions (horn (k + 1) (0 : Fin (k + 2)) :
      (Δ[k + 1] : SSet.{u}).Subcomplex).ι :=
    SSet.anodyneExtensions.horn_ι 0
  have hlp_horn : HasLiftingProperty (horn (k + 1) (0 : Fin (k + 2)) :
      (Δ[k + 1] : SSet.{u}).Subcomplex).ι (p.app (op c)) :=
    (SSet.anodyneExtensions_eq_llp_rlp ▸ hHorn_anod) (p.app (op c))
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (hp (op c)))
  have hsq_horn : CommSq (hornZeroToBoundary k ≫ u)
      (horn (k + 1) (0 : Fin (k + 2)) : (Δ[k + 1] : SSet.{u}).Subcomplex).ι
      (p.app (op c)) v := ⟨by
    rw [Category.assoc, ← hsq, ← Category.assoc]
    rfl⟩
  let w : (Δ[k + 1] : SSet.{u}) ⟶ E.obj (op c) := hsq_horn.lift
  have hw_horn : (horn (k + 1) (0 : Fin (k + 2)) : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ w =
      hornZeroToBoundary k ≫ u := hsq_horn.fac_left
  have hw_p : w ≫ p.app (op c) = v := hsq_horn.fac_right
  -- Step 2: Compare the 0-th faces `u₀` and `w₀`, which agree on `∂Δ[k]`.
  let u₀ : (Δ[k] : SSet.{u}) ⟶ E.obj (op c) := boundaryFaceZero k ≫ u
  let w₀ : (Δ[k] : SSet.{u}) ⟶ E.obj (op c) := stdSimplex.δ (0 : Fin (k + 2)) ≫ w
  have huw_bd : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ u₀ =
      (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ w₀ := by
    ext n s
    rcases n with ⟨⟨dn⟩⟩
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
    have hmem : ((stdSimplex.δ (0 : Fin (k + 2))).app (op ⦋dn⦌) s.1) ∈
        (horn (k + 1) (0 : Fin (k + 2)) : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋dn⦌) := by
      refine (SSet.mem_horn_iff_notMem_range _ 0).2 ⟨j.succ, Fin.succ_ne_zero j, ?_⟩
      rintro ⟨i, hi⟩
      exact hj ⟨i, Fin.succ_injective _ hi⟩
    let s' : (horn (k + 1) (0 : Fin (k + 2)) : SSet.{u}) _⦋dn⦌ := ⟨_, hmem⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hw_horn (op ⦋dn⦌)) s'
    exact h.symm
  have hu₀_p : u₀ ≫ p.app (op c) = stdSimplex.δ (0 : Fin (k + 2)) ≫ v := by
    dsimp only [u₀]
    rw [Category.assoc, ← hsq, ← Category.assoc]
    rfl
  have hw₀_p : w₀ ≫ p.app (op c) = stdSimplex.δ (0 : Fin (k + 2)) ≫ v := by
    dsimp only [w₀]
    rw [Category.assoc, hw_p]
  -- Step 3: Build the `∂Δ[k] ↪ Δ[k]` lifting problem against `fibrantDiagonal p` over `c`.
  let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor Cᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
  let U : (∂Δ[k] : SSet.{u}) ⟶ (cotensorObj (Δ[1] : SSet.{u}) E).obj (op c) :=
    (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ u₀ ≫ (constPathMap E).app (op c)
  let V : (Δ[k] : SSet.{u}) ⟶ (fibrantDiagonalTarget p).obj (op c) :=
    (P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj (op c))).lift
      (CartesianMonoidalCategory.lift u₀ w₀ ≫ pairToBoundaryOneHom (E.obj (op c)))
      (stdSimplex.δ (0 : Fin (k + 2)) ≫ v ≫ (constPathMap B).app (op c))
      (by
        change (CartesianMonoidalCategory.lift u₀ w₀ ≫ pairToBoundaryOneHom (E.obj (op c))) ≫
            (ihom (∂Δ[1] : SSet.{u})).map (p.app (op c)) =
          (stdSimplex.δ (0 : Fin (k + 2)) ≫ v ≫ constPathMapSSet (B.obj (op c))) ≫
            (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (B.obj (op c))
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
          pairToBoundaryOneHom, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_natural_left, constPathMapSSet, MonoidalClosed.uncurry_curry]
        ext n ⟨t, x⟩
        rcases n with ⟨⟨dn⟩⟩
        change (p.app (op c)).app (op ⦋dn⦌) (if t.1 0 = 0 then u₀.app (op ⦋dn⦌) x
            else w₀.app (op ⦋dn⦌) x) =
          (stdSimplex.δ (0 : Fin (k + 2)) ≫ v).app (op ⦋dn⦌) x
        split_ifs
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app hu₀_p (op ⦋dn⦌)) x
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app hw₀_p (op ⦋dn⦌)) x)
  have hsq_diag : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ V =
      U ≫ (fibrantDiagonal p).app (op c) := by
    apply (P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj (op c))).hom_ext
    · rw [Category.assoc, (P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj (op c))).lift_fst,
        Category.assoc]
      change (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫
          CartesianMonoidalCategory.lift u₀ w₀ ≫ pairToBoundaryOneHom (E.obj (op c)) =
        U ≫ ((fibrantDiagonal p).app (op c) ≫ P.fst.app (op c))
      rw [show (fibrantDiagonal p).app (op c) ≫ P.fst.app (op c) =
          (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (E.obj (op c)) from
            NatTrans.congr_app P.π_fst (op c)]
      change (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫
          CartesianMonoidalCategory.lift u₀ w₀ ≫ pairToBoundaryOneHom (E.obj (op c)) =
        ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ u₀ ≫ constPathMapSSet (E.obj (op c))) ≫
          (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (E.obj (op c))
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        pairToBoundaryOneHom, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left, constPathMapSSet, MonoidalClosed.uncurry_curry]
      ext n ⟨t, x⟩
      rcases n with ⟨⟨dn⟩⟩
      change (if t.1 0 = 0 then u₀.app (op ⦋dn⦌) x.1 else w₀.app (op ⦋dn⦌) x.1) =
        ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ u₀).app (op ⦋dn⦌) x
      split_ifs
      · rfl
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app huw_bd (op ⦋dn⦌)) x).symm
    · rw [Category.assoc, (P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj (op c))).lift_snd,
        Category.assoc]
      change _ = U ≫ ((fibrantDiagonal p).app (op c) ≫ P.snd.app (op c))
      rw [show (fibrantDiagonal p).app (op c) ≫ P.snd.app (op c) =
          (((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[1] : SSet.{u}))).map p).app (op c) from
            NatTrans.congr_app P.π_snd (op c)]
      dsimp only [U]
      rw [Category.assoc, Category.assoc,
        show (constPathMap E).app (op c) ≫
            (((diagramCotensorBifunctor Cᵒᵖ).obj (op (Δ[1] : SSet.{u}))).map p).app (op c) =
          p.app (op c) ≫ (constPathMap B).app (op c) from
            (NatTrans.congr_app (constPathMap_naturality p) (op c)).symm,
        ← Category.assoc u₀, hu₀_p, Category.assoc]
  -- Step 4: Apply `hdiag` and lift over every `g : d ⟶ c` in the resulting covering sieve!
  refine J.superset_covering ?_ (hdiag c U V hsq_diag)
  intro d g ⟨L, hL₁, hL₂⟩
  let : Fibration (p.app (op d)) := hp (op d)
  let L' : (Δ[k] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (E.obj (op d)) := L
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[k] ⟶ E.obj (op d) := MonoidalClosed.uncurry L'
  have hH_bd : ((Δ[1] : SSet.{u}) ◁ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι) ≫ H =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (∂Δ[k] : SSet.{u}) ≫
        (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ u₀ ≫ E.map g.op := by
    have hL₁' : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ L' =
        ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ u₀ ≫ E.map g.op) ≫
          constPathMapSSet (E.obj (op d)) := by
      refine hL₁.trans ?_
      dsimp only [U]
      rw [Category.assoc, Category.assoc, ← (constPathMap E).naturality g.op,
        ← Category.assoc u₀, ← Category.assoc _ u₀]
      rfl
    dsimp only [H]
    rw [← MonoidalClosed.uncurry_natural_left, hL₁', MonoidalClosed.uncurry_natural_left,
      constPathMapSSet, MonoidalClosed.uncurry_curry]
    simp
  have hH_p : H ≫ p.app (op d) =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[k] : SSet.{u}) ≫
        stdSimplex.δ (0 : Fin (k + 2)) ≫ v ≫ B.map g.op := by
    have h2 : (L ≫ (fibrantDiagonal p).app (op d)) ≫ P.snd.app (op d) =
        (V ≫ P.pt.map g.op) ≫ P.snd.app (op d) := congrArg (· ≫ P.snd.app (op d)) hL₂
    rw [Category.assoc,
      show (fibrantDiagonal p).app (op d) ≫ P.snd.app (op d) =
        (ihom (Δ[1] : SSet.{u})).map (p.app (op d)) from NatTrans.congr_app P.π_snd (op d),
      Category.assoc, P.snd.naturality g.op, ← Category.assoc,
      show V ≫ P.snd.app (op c) = stdSimplex.δ (0 : Fin (k + 2)) ≫ v ≫ (constPathMap B).app (op c) from
        (P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj (op c))).lift_snd _ _ _] at h2
    have h2' : L' ≫ (ihom (Δ[1] : SSet.{u})).map (p.app (op d)) =
        (stdSimplex.δ (0 : Fin (k + 2)) ≫ v ≫ B.map g.op) ≫
          constPathMapSSet (B.obj (op d)) := by
      refine h2.trans ?_
      rw [Category.assoc, Category.assoc, ← (constPathMap B).naturality g.op,
        ← Category.assoc v, ← Category.assoc (stdSimplex.δ _)]
      rfl
    dsimp only [H]
    rw [← MonoidalClosed.uncurry_natural_right, h2', MonoidalClosed.uncurry_natural_left,
      constPathMapSSet, MonoidalClosed.uncurry_curry]
    simp
  have hH_face : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[k]) ≫ H =
      MonoidalClosed.uncurry (CartesianMonoidalCategory.lift (u₀ ≫ E.map g.op) (w₀ ≫ E.map g.op) ≫
        pairToBoundaryOneHom (E.obj (op d))) := by
    have h1 : (L ≫ (fibrantDiagonal p).app (op d)) ≫ P.fst.app (op d) =
        (V ≫ P.pt.map g.op) ≫ P.fst.app (op d) := congrArg (· ≫ P.fst.app (op d)) hL₂
    rw [Category.assoc,
      show (fibrantDiagonal p).app (op d) ≫ P.fst.app (op d) =
        (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (E.obj (op d)) from
          NatTrans.congr_app P.π_fst (op d),
      Category.assoc, P.fst.naturality g.op, ← Category.assoc,
      show V ≫ P.fst.app (op c) =
          CartesianMonoidalCategory.lift u₀ w₀ ≫ pairToBoundaryOneHom (E.obj (op c)) from
        (P.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj (op c))).lift_fst _ _ _] at h1
    have h1' : MonoidalClosed.uncurry (L' ≫
        (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app (E.obj (op d))) =
        MonoidalClosed.uncurry ((CartesianMonoidalCategory.lift u₀ w₀ ≫
          pairToBoundaryOneHom (E.obj (op c))) ≫ (ihom (∂Δ[1] : SSet.{u})).map (E.map g.op)) :=
      congrArg MonoidalClosed.uncurry h1
    rw [MonoidalClosed.uncurry_pre_app] at h1'
    refine h1'.trans ?_
    congr 1
    rw [Category.assoc, ← pairToBoundaryOneHom_naturality (E.map g.op), ← Category.assoc]
    congr 1
  have hH_zero : ∀ {dn : ℕ} (t : (Δ[1] : SSet.{u}) _⦋dn⦌)
      (x : (Δ[k] : SSet.{u}) _⦋dn⦌), (∀ i, t i = 0) →
      H.app (op ⦋dn⦌) (t, x) = (u₀ ≫ E.map g.op).app (op ⦋dn⦌) x := fun {dn} t x ht ↦ by
    have hmem : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋dn⦌) :=
      (SSet.mem_boundary_iff_notMem_range t).2 ⟨1, fun ⟨i, hi⟩ ↦ by
        rw [ht i] at hi; exact absurd hi (by decide)⟩
    have h := congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⊗ Δ[k] ⟶ E.obj (op d) ↦
      φ.app (op ⦋dn⦌) (⟨t, hmem⟩, x)) hH_face
    refine h.trans ?_
    rw [MonoidalClosed.uncurry_natural_left, pairToBoundaryOneHom, MonoidalClosed.uncurry_curry]
    change (if t 0 = 0 then (u₀ ≫ E.map g.op).app (op ⦋dn⦌) x
      else (w₀ ≫ E.map g.op).app (op ⦋dn⦌) x) = _
    rw [ht 0]
    rfl
  have hH_one : ∀ {dn : ℕ} (t : (Δ[1] : SSet.{u}) _⦋dn⦌)
      (x : (Δ[k] : SSet.{u}) _⦋dn⦌), (∀ i, t i = 1) →
      H.app (op ⦋dn⦌) (t, x) = (w₀ ≫ E.map g.op).app (op ⦋dn⦌) x := fun {dn} t x ht ↦ by
    have hmem : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋dn⦌) :=
      (SSet.mem_boundary_iff_notMem_range t).2 ⟨0, fun ⟨i, hi⟩ ↦ by
        rw [ht i] at hi; exact absurd hi (by decide)⟩
    have h := congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⊗ Δ[k] ⟶ E.obj (op d) ↦
      φ.app (op ⦋dn⦌) (⟨t, hmem⟩, x)) hH_face
    refine h.trans ?_
    rw [MonoidalClosed.uncurry_natural_left, pairToBoundaryOneHom, MonoidalClosed.uncurry_curry]
    change (if t 0 = 0 then (u₀ ≫ E.map g.op).app (op ⦋dn⦌) x
      else (w₀ ≫ E.map g.op).app (op ⦋dn⦌) x) = _
    rw [ht 0]
    rfl
  -- Step 5: Construct the homotopy `Ψ_bd : Δ[1] ⊗ ∂Δ[k + 1] ⟶ E(d)` directly on simplices!
  let Ψ_bd : (Δ[1] : SSet.{u}) ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ E.obj (op d) :=
    { app := fun n ↦
        match n with
        | Opposite.op ⟨dn⟩ => TypeCat.ofHom fun p_pair ↦
            if h0 : (0 : Fin (k + 2)) ∈ Set.range p_pair.2.1 then
              (u ≫ E.map g.op).app (op ⦋dn⦌) p_pair.2
            else
              H.app (op ⦋dn⦌) (p_pair.1, liftFaceZero p_pair.2.1 h0)
      naturality := fun {m n} f ↦ by
        rcases m with ⟨⟨dm⟩⟩; rcases n with ⟨⟨dn⟩⟩
        apply ConcreteCategory.hom_ext; rintro ⟨t, s⟩
        change (if h0' : (0 : Fin (k + 2)) ∈ Set.range ((Δ[k + 1] : SSet.{u}).map f s.1) then
            (u ≫ E.map g.op).app (op ⦋dn⦌) ((∂Δ[k + 1] : SSet.{u}).map f s)
          else
            H.app (op ⦋dn⦌) ((Δ[1] : SSet.{u}).map f t,
              liftFaceZero ((Δ[k + 1] : SSet.{u}).map f s.1) h0')) =
          (E.obj (op d)).map f
            (if h0 : (0 : Fin (k + 2)) ∈ Set.range s.1 then
              (u ≫ E.map g.op).app (op ⦋dm⦌) s
            else
              H.app (op ⦋dm⦌) (t, liftFaceZero s.1 h0))
        by_cases h0 : (0 : Fin (k + 2)) ∈ Set.range s.1
        · simp only [h0, ↓reduceDIte]
          by_cases h0' : (0 : Fin (k + 2)) ∈ Set.range ((Δ[k + 1] : SSet.{u}).map f s.1)
          · simp only [h0', ↓reduceDIte]
            exact ConcreteCategory.congr_hom ((u ≫ E.map g.op).naturality f) s
          · simp only [h0', ↓reduceDIte]
            obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
            have hj0 : j ≠ 0 := fun h ↦ hj (h ▸ h0)
            have hmem_k : liftFaceZero ((Δ[k + 1] : SSet.{u}).map f s.1) h0' ∈
                (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋dn⦌) := by
              refine (SSet.mem_boundary_iff_notMem_range _).2 ⟨j.pred hj0, ?_⟩
              rintro ⟨i, hi⟩
              have hi' : ((Δ[k + 1] : SSet.{u}).map f s.1) i = j := by
                have h1 : (liftFaceZero ((Δ[k + 1] : SSet.{u}).map f s.1) h0' i).succ = j := by
                  have := congrArg Fin.succ hi
                  simpa only [Fin.succ_pred] using this
                exact (Fin.succ_pred _ fun h ↦ h0' ⟨i, h⟩).symm.trans h1
              exact hj ⟨f.unop.toOrderHom i, hi'⟩
            let xk : (∂Δ[k] : SSet.{u}) _⦋dn⦌ := ⟨_, hmem_k⟩
            have hbd := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (∂Δ[k] : SSet.{u}) ⟶ E.obj (op d) ↦
              φ.app (op ⦋dn⦌) ((Δ[1] : SSet.{u}).map f t, xk)) hH_bd
            refine hbd.trans ?_
            have hface_eq : (boundaryFaceZero k).app (op ⦋dn⦌) xk.1 =
                (∂Δ[k + 1] : SSet.{u}).map f s := by
              apply Subtype.ext
              exact liftFaceZero_δ_zero _ h0'
            change ((u ≫ E.map g.op).app (op ⦋dn⦌) ((boundaryFaceZero k).app (op ⦋dn⦌) xk.1)) = _
            rw [hface_eq]
            exact ConcreteCategory.congr_hom ((u ≫ E.map g.op).naturality f) s
        · have h0' : (0 : Fin (k + 2)) ∉ Set.range ((Δ[k + 1] : SSet.{u}).map f s.1) := by
            rintro ⟨i, hi⟩
            exact h0 ⟨f.unop.toOrderHom i, hi⟩
          simp only [h0, h0', ↓reduceDIte]
          rw [← liftFaceZero_naturality f s.1 h0 h0']
          exact congrArg (fun φ : ((Δ[1] : SSet.{u}) ⊗ Δ[k]).obj (op ⦋dm⦌) ⟶ (E.obj (op d)).obj (op ⦋dn⦌) ↦
            φ (t, liftFaceZero s.1 h0)) (H.naturality f) }
  -- Step 6: Glue `Ψ_bd` with `w ≫ E.map g.op` on `Δ[1] ⊗ ∂Δ[k+1] ∪ Δ[0] ⊗ Δ[k+1]` and lift!
  let P_box := PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι
  have hδ0_triv : trivialCofibrations SSet.{u}
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    have hanod : anodyneExtensions (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
        ⟨inferInstance, simplicialGeometricWeakEquivalences_stdSimplex _⟩
    have hc : Cofibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      (cofibration_iff _).2 (inferInstance : Mono _)
    exact ⟨(cofibration_iff _).1 hc,
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 hanod).2⟩
  have hPbox_triv : trivialCofibrations SSet.{u} P_box.ι :=
    (kanQuillen_cartesian_pushoutProduct P_box ((cofibration_iff _).2 hδ0_triv.1)
      ((cofibration_iff _).2 (inferInstance : Mono _))).2
      (Or.inl ((weakEquivalence_iff _).2 hδ0_triv.2))
  let Ψ : P_box.pt ⟶ E.obj (op d) :=
    P_box.isPushout.desc
      Ψ_bd
      (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫ w ≫ E.map g.op)
      (by
        ext n ⟨t0, s⟩
        rcases n with ⟨⟨dn⟩⟩
        change (if h0 : (0 : Fin (k + 2)) ∈ Set.range s.1 then
            (u ≫ E.map g.op).app (op ⦋dn⦌) s
          else
            H.app (op ⦋dn⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋dn⦌) t0, liftFaceZero s.1 h0)) =
          (w ≫ E.map g.op).app (op ⦋dn⦌) s.1
        by_cases h0 : (0 : Fin (k + 2)) ∈ Set.range s.1
        · simp only [h0, ↓reduceDIte]
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
          have hj0 : j ≠ 0 := fun h ↦ hj (h ▸ h0)
          let s_horn : (horn (k + 1) (0 : Fin (k + 2)) : SSet.{u}) _⦋dn⦌ :=
            ⟨s.1, (SSet.mem_horn_iff_notMem_range s.1 0).2 ⟨j, hj0, hj⟩⟩
          have hw_eq := ConcreteCategory.congr_hom (NatTrans.congr_app hw_horn (op ⦋dn⦌)) s_horn
          exact (congrArg ((E.map g.op).app (op ⦋dn⦌)) hw_eq).symm
        · simp only [h0, ↓reduceDIte]
          have ht1 : ∀ i, ((stdSimplex.δ (0 : Fin 2)).app (op ⦋dn⦌) t0) i = 1 := fun i ↦
            Fin.eq_one_of_ne_zero _ (Fin.succ_ne_zero _)
          rw [hH_one _ _ ht1]
          change (w ≫ E.map g.op).app (op ⦋dn⦌)
              ((stdSimplex.δ (0 : Fin (k + 2))).app (op ⦋dn⦌) (liftFaceZero s.1 h0)) =
            (w ≫ E.map g.op).app (op ⦋dn⦌) s.1
          rw [liftFaceZero_δ_zero s.1 h0])
  have hsq_box : CommSq Ψ P_box.ι (p.app (op d))
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫ v ≫ B.map g.op) := by
    refine ⟨P_box.isPushout.hom_ext ?_ ?_⟩
    · rw [P_box.inl_ι_assoc, P_box.isPushout.inl_desc_assoc]
      ext n ⟨t, s⟩
      rcases n with ⟨⟨dn⟩⟩
      change (p.app (op d)).app (op ⦋dn⦌)
          (if h0 : (0 : Fin (k + 2)) ∈ Set.range s.1 then
            (u ≫ E.map g.op).app (op ⦋dn⦌) s
          else
            H.app (op ⦋dn⦌) (t, liftFaceZero s.1 h0)) =
        (v ≫ B.map g.op).app (op ⦋dn⦌) s.1
      by_cases h0 : (0 : Fin (k + 2)) ∈ Set.range s.1
      · simp only [h0, ↓reduceDIte]
        have hsq_d : (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ (v ≫ B.map g.op) =
            (u ≫ E.map g.op) ≫ p.app (op d) := by
          rw [← Category.assoc, hsq, Category.assoc, ← p.naturality g.op, Category.assoc]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hsq_d (op ⦋dn⦌)) s).symm
      · simp only [h0, ↓reduceDIte]
        have hp_H := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[k] ⟶ B.obj (op d) ↦
          φ.app (op ⦋dn⦌) (t, liftFaceZero s.1 h0)) hH_p
        refine hp_H.trans ?_
        change (v ≫ B.map g.op).app (op ⦋dn⦌)
            ((stdSimplex.δ (0 : Fin (k + 2))).app (op ⦋dn⦌) (liftFaceZero s.1 h0)) = _
        rw [liftFaceZero_δ_zero s.1 h0]
    · rw [P_box.inr_ι_assoc, P_box.isPushout.inr_desc_assoc]
      simp only [Category.assoc, p.naturality g.op, ← Category.assoc w, hw_p]
      simp
  have hlp_box : HasLiftingProperty P_box.ι (p.app (op d)) :=
    ((trivialCofibrations_rlp SSet.{u}).symm ▸ (fibration_iff (p.app (op d))).1 (hp (op d))) _
      hPbox_triv
  let G_lift : (Δ[1] : SSet.{u}) ⊗ Δ[k + 1] ⟶ E.obj (op d) := hsq_box.lift
  let slice0 : (Δ[k + 1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[k + 1] :=
    CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)) (𝟙 _)
  refine ⟨slice0 ≫ G_lift, ?_, ?_⟩
  · apply SSet.hom_ext
    rintro ⟨⟨dn⟩⟩
    apply ConcreteCategory.hom_ext
    intro s
    have hfac := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ E.obj (op d) ↦
      φ.app (op ⦋dn⦌) ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) :
        (Δ[1] : SSet.{u}) _⦋0⦌)).app (op ⦋dn⦌) s.1, s))
      (congrArg (P_box.inl ≫ ·) hsq_box.fac_left)
    rw [P_box.inl_ι_assoc, P_box.isPushout.inl_desc] at hfac
    refine hfac.trans ?_
    change (if h0 : (0 : Fin (k + 2)) ∈ Set.range s.1 then
        (u ≫ E.map g.op).app (op ⦋dn⦌) s
      else
        H.app (op ⦋dn⦌)
          ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)).app
            (op ⦋dn⦌) s.1, liftFaceZero s.1 h0)) =
      (u ≫ E.map g.op).app (op ⦋dn⦌) s
    by_cases h0 : (0 : Fin (k + 2)) ∈ Set.range s.1
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      rw [hH_zero _ _ (fun _ ↦ rfl)]
      change (u ≫ E.map g.op).app (op ⦋dn⦌)
        ((boundaryFaceZero k).app (op ⦋dn⦌) (liftFaceZero s.1 h0)) = _
      congr 1
      apply Subtype.ext
      exact liftFaceZero_δ_zero s.1 h0
  · rw [Category.assoc, hsq_box.fac_right]
    simp [slice0]

end

end HigherToposTheory.LocalModelStructure
