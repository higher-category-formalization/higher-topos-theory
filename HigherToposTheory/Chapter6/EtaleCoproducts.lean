module

public import HigherToposTheory.Chapter6.EtaleToposSubcategory
public import HigherToposTheory.Chapter6.RTopCoproducts
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EtaleComposites
import HigherToposTheory.Chapter6.EtaleOverCoproducts
import HigherToposTheory.Chapter6.EtaleProductProjections
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SlicewiseEquivalences
import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.GeometricMorphismClasses
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter6.CartesianEdgeColimits

/-!
# Small coproducts in `RTop^ét`

This is step (a) of the proof of
[HTT Theorem 6.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=641):
the ∞-category `RTop^ét` of ∞-topoi and étale geometric morphisms admits small coproducts
(`admitsSmallCoproducts_rTopEt`), and the inclusion `RTop^ét ⟶ RTop` preserves them
(`preservesSmallCoproducts_rTopEt_ι`).

Let `X` be a coproduct in `RTop` of a small family of ∞-topoi `X_a`.

- `IsCoproductDiagram.isEtale_of_pushforward_eq_leg`: the morphisms `X_a ⟶ X` are étale. Up to an
  equivalence they are the geometric morphisms from the `X_a` to their product as ∞-categories.
- `IsCoproductDiagram.isEtale_iff_forall_comp`: a geometric morphism `X ⟶ Z` is étale if and only
  if all the composites `X_a ⟶ X ⟶ Z` are.

So a coproduct diagram of `RTop` lies in `RTop^ét`, and it has the universal property there, since
`RTop^ét` contains every simplex of `RTop` whose edges it contains.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.CartesianEdgeColimits HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace IsCoproductDiagram

variable {A : Type (u + 2)} [Small.{u} A]
  {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}

/-- **The legs of a coproduct of ∞-topoi are étale.** -/
theorem isEtale_of_pushforward_eq_leg (hq : IsCoproductDiagram q) (a : A)
    (φ : GeometricMorphism.{u, u + 1}
      (vertexCarrier ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)).1)
      (vertexCarrier (colimitConeApex q).1))
    (hφ : φ.pushforward = edgePushforward (colimitConeLeg q (discreteVertex a))) : φ.IsEtale := by
  let ι : Type (u + 1) := ULift.{u + 1} (Shrink.{u} A)
  let σ : ι ≃ A := Equiv.ulift.trans (equivShrink A).symm
  have : Small.{u} ι := ⟨Shrink.{u} A, ⟨Equiv.ulift⟩⟩
  choose Φ hΦ using fun i : ι ↦
    exists_geometricMorphism_edgePushforward (colimitConeLeg q (discreteVertex (σ i)))
  obtain ⟨ψ, hψ, h⟩ := hq.exists_equivalence_pi σ Φ hΦ
  obtain ⟨i, rfl⟩ := σ.surjective a
  have key : (Φ i).IsEtale := by
    choose t ht using fun j ↦ (Φ j).sourceTopos.connectivityAmbient.exists_isFinal
    exact (GeometricMorphism.isEtale_iff_of_comp (Φ i) ψ
      (productGeometricMorphism (fun j ↦ (Φ j).sourceTopos) ht i) (h i).symm
        (EtaleSliceFibration.GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward
          ψ hψ)).2
          (isEtale_productGeometricMorphism _ ht i)
  rw [← isEtaleRightGeometricMorphism_pushforward_iff] at key ⊢
  rwa [hφ, ← hΦ i]

/-- **Étale morphisms out of a coproduct of ∞-topoi.** A geometric morphism `χ : X ⟶ Z` from the
coproduct `X` of a small family of ∞-topoi `X_a` is étale if and only if all its composites
`X_a ⟶ X ⟶ Z` are. -/
theorem isEtale_iff_forall_comp (hq : IsCoproductDiagram q) {Z : SSet.{u + 1}}
    (χ : GeometricMorphism.{u, u + 1} (vertexCarrier (colimitConeApex q).1) Z)
    (φ : ∀ a, GeometricMorphism.{u, u + 1}
      (vertexCarrier ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)).1)
      (vertexCarrier (colimitConeApex q).1))
    (hφ : ∀ a, (φ a).pushforward = edgePushforward (colimitConeLeg q (discreteVertex a))) :
    χ.IsEtale ↔ ∀ a, ((φ a).comp χ).IsEtale := by
  refine ⟨fun h a ↦ (GeometricMorphism.isEtale_comp_iff (φ a) h).2
    (hq.isEtale_of_pushforward_eq_leg a (φ a) (hφ a)), fun h ↦ ?_⟩
  let ι : Type (u + 1) := ULift.{u + 1} (Shrink.{u} A)
  let σ : ι ≃ A := Equiv.ulift.trans (equivShrink A).symm
  have : Small.{u} ι := ⟨Shrink.{u} A, ⟨Equiv.ulift⟩⟩
  obtain ⟨ψ, hψ, hπ⟩ := hq.exists_equivalence_pi σ (fun i ↦ φ (σ i)) fun i ↦ hφ (σ i)
  have := χ.sourceTopos.quasicategory_ambient
  have := χ.targetTopos.quasicategory_ambient
  have := ψ.targetTopos.quasicategory_ambient
  have hX (i : ι) := (φ (σ i)).sourceTopos
  have hψ' :=
    EtaleSliceFibration.GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward ψ hψ
  -- `ψ_* ≫ ψ^*` is homotopic to the identity, since `ψ_*` is an equivalence.
  have hid : AreHomotopic (ψ.pushforward ≫ ψ.inverseImage) (𝟙 _) := by
    obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hψ
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at h₁ h₂
    exact ((ψ.adjunction.areHomotopic_of_commonRightAdjoint
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)).comp_left _).trans h₁
  have hg : IsEtaleInverseImage (χ.inverseImage ≫ ψ.pushforward) := by
    refine (isEtaleInverseImage_pi_iff χ.targetTopos hX).2 fun i ↦ ?_
    refine IsEtaleInverseImage.of_areHomotopic (h (σ i)) ?_
    have h₁ := ((hπ i).comp_left (χ.inverseImage ≫ ψ.pushforward)).symm
    have h₂ := (hid.comp_right (φ (σ i)).inverseImage).comp_left χ.inverseImage
    simp only [Category.assoc, Category.id_comp] at h₁ h₂ ⊢
    exact (h₁.trans h₂).symm
  obtain ⟨t, ht⟩ := χ.sourceTopos.connectivityAmbient.exists_isFinal
  refine IsEtaleInverseImage.of_areHomotopic (hg.comp hψ' ht) ?_
  have h₁ := hid.comp_left χ.inverseImage
  simpa only [Category.assoc, Category.comp_id] using h₁

/-- The legs of a coproduct diagram of `RTop` are morphisms of `RTop^ét`. -/
theorem leg_mem_rTopEt (hq : IsCoproductDiagram q) (a : A) :
    (colimitConeLeg q (discreteVertex a)).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  obtain ⟨φ, hφ⟩ := exists_geometricMorphism_edgePushforward (colimitConeLeg q (discreteVertex a))
  exact (edge_mem_rTopEt_iff_isEtale _ φ hφ).2 (hq.isEtale_of_pushforward_eq_leg a φ hφ)

/-- A morphism of `RTop` out of a coproduct lies in `RTop^ét` if its composites with the legs
do. -/
theorem mem_rTopEt_of_forall_comp (hq : IsCoproductDiagram q) {w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge (colimitConeApex q) w)
    (h : ∀ a, ∃ g : Edge ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)) w,
      homMk (colimitConeLeg q (discreteVertex a)) ≫ homMk e = homMk g ∧
        g.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)) : e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  obtain ⟨χ, hχ⟩ := exists_geometricMorphism_edgePushforward e
  choose φ hφ using fun a ↦
    exists_geometricMorphism_edgePushforward (colimitConeLeg q (discreteVertex a))
  refine (edge_mem_rTopEt_iff_isEtale e χ hχ).2 ((hq.isEtale_iff_forall_comp χ φ hφ).2 fun a ↦ ?_)
  obtain ⟨g, hg, hg'⟩ := h a
  have := (φ a).sourceTopos.quasicategory_ambient
  have := χ.targetTopos.quasicategory_ambient
  rw [edge_mem_rTopEt_iff] at hg'
  rw [← isEtaleRightGeometricMorphism_pushforward_iff]
  have hh := (homMk_comp_homMk_rTop_iff _ e g).1 hg
  rw [← hφ a, ← hχ] at hh
  exact (isEtaleRightGeometricMorphism_iff_of_areHomotopic hh).1 hg'

end IsCoproductDiagram

/-- A small family of ∞-topoi has a coproduct in `RTop^ét` which is also a coproduct in `RTop`. -/
theorem exists_isCoproductDiagram_rTopEt {A : Type (u + 2)} [Small.{u} A]
    (X : A → (rTopEt.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}),
      simplicialJoinInl _ _ ≫ q = discreteDiagram X ∧ IsCoproductDiagram q ∧
        IsCoproductDiagram (q ≫ rTopEt.{u}.ι) := by
  let S := rTopEt.{u}
  have hS : IsVertexEdgeDetermined S := isVertexEdgeDetermined_homotopySubcategory _
    fun _ _ h ↦ WideSubcategory.ext h
  obtain ⟨q₀, hb, hq₀⟩ := admitsSmallCoproducts_rTop A fun a ↦ (X a).1
  have hb' : simplicialJoinInl _ _ ≫ q₀ = discreteDiagram X ≫ S.ι := hb.trans
    (discreteNerve_hom_ext_of_vertices fun a ↦ (discreteDiagram_app_zero _ a).trans
      (congrArg Subtype.val (discreteDiagram_app_zero X a)).symm)
  have hleg (k : (nerve (Discrete A)) _⦋0⦌) : (colimitConeLeg q₀ k).edge ∈ S.obj (op ⦋1⦌) := by
    obtain ⟨a, rfl⟩ : ∃ a, discreteVertex a = k :=
      ⟨(k.obj 0).as, CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; rfl)
        fun _ _ _ ↦ Subsingleton.elim _ _⟩
    exact hq₀.leg_mem_rTopEt a
  -- The cone lies in `RTop^ét`, since all its edges do.
  have hedge (e : (Δ[1] : SSet.{u + 2}) ⟶ simplicialJoin (nerve (Discrete A)) Δ[0]) :
      SSet.yonedaEquiv (e ≫ q₀) ∈ S.obj (op ⦋1⦌) := by
    have hι {T : SSet.{u + 2}} (f : (Δ[1] : SSet.{u + 2}) ⟶ T) (g : T ⟶ (S : SSet.{u + 2})) :
        SSet.yonedaEquiv (f ≫ g ≫ S.ι) ∈ S.obj (op ⦋1⦌) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact Subtype.property _
    rcases join_edge_cases e with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨x, y, rfl⟩
    · rw [Category.assoc, hb']
      exact hι a _
    · have h : simplicialJoinInr (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ≫ q₀ =
          SSet.yonedaEquiv.symm (⟨colimitConeApex q₀, mem_rTopEt_vertex _⟩ :
            (S : SSet.{u + 2}) _⦋0⦌) ≫ S.ι := by
        apply SSet.yonedaEquiv.injective
        exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg (S.ι.app (op ⦋0⦌))
          (Equiv.apply_symm_apply SSet.yonedaEquiv (⟨colimitConeApex q₀, mem_rTopEt_vertex _⟩ :
            (S : SSet.{u + 2}) _⦋0⦌)))).symm
      rw [Category.assoc, h]
      exact hι b _
    · obtain rfl : y = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      refine (congrArg (· ∈ S.obj (op ⦋1⦌)) ?_).mp (hleg x)
      rw [colimitConeLeg_edge, mixedEdge, Category.assoc]
      congr 4
      exact Prod.ext rfl (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hr : Subcomplex.range q₀ ≤ S := by
    rintro ⟨n⟩ _ ⟨x, rfl⟩
    induction n using SimplexCategory.rec with | _ n
    refine hS _ (fun _ ↦ mem_rTopEt_vertex _) fun e ↦ ?_
    have h := hedge (stdSimplex.map e ≫ SSet.yonedaEquiv.symm x)
    rwa [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at h
  let q := Subcomplex.lift q₀ hr
  have hqι : q ≫ S.ι = q₀ := Subcomplex.lift_ι _ _
  have hcol : IsColimitDiagram (q ≫ S.ι) := hqι ▸ hq₀
  refine ⟨q, (cancel_mono S.ι).1 ((Category.assoc _ _ _).trans (hqι ▸ hb')),
    isColimitDiagram_of_subcomplex_edgeDetection hS q hcol fun y e h₁ h₀ h ↦ ?_, hcol⟩
  have hq₀' : IsCoproductDiagram (q ≫ S.ι) := hcol
  have hs : (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv e) = colimitConeApex (q ≫ S.ι) :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv h₁)
  let E : Edge (colimitConeApex (q ≫ S.ι)) y.1 := Edge.mk (SSet.yonedaEquiv e) hs
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv h₀).trans
      (Equiv.apply_symm_apply _ _)))
  refine hq₀'.mem_rTopEt_of_forall_comp E fun a ↦ ?_
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := h (discreteVertex a)
  have hd (i : Fin 3) : (rTop.{u} : SSet.{u + 2}).δ i (SSet.yonedaEquiv τ) =
      SSet.yonedaEquiv (stdSimplex.δ i ≫ τ) := (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  have hl : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ) =
      (colimitConeLeg (q ≫ S.ι) (discreteVertex a)).edge := by
    rw [hτ₂, colimitConeLeg_edge, rightConeDiagramEdge, SSet.yonedaEquiv_symm_zero]
    rfl
  have h₁₁ : (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv τ)) =
      (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 2 (SSet.yonedaEquiv τ)) :=
    (ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (i := (1 : Fin 2))
      (j := (1 : Fin 2)) le_rfl) _).symm
  have h₀₁ : (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv τ)) =
      (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv τ)) :=
    ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (i := (0 : Fin 2))
      (j := (0 : Fin 2)) le_rfl) _
  let g : Edge ((colimitConeDiagram (q ≫ S.ι)).app (op ⦋0⦌) (discreteVertex a)) y.1 :=
    Edge.mk ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv τ))
      (h₁₁.trans (((congrArg _ ((hd 2).trans hl))).trans (Edge.src_eq _)))
      (h₀₁.trans ((congrArg _ ((hd 0).trans (congrArg SSet.yonedaEquiv hτ₀))).trans E.tgt_eq))
  refine ⟨g, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv τ)
    ((hd 2).trans hl) ((hd 0).trans (congrArg SSet.yonedaEquiv hτ₀)) rfl), ?_⟩
  exact (congrArg (· ∈ S.obj (op ⦋1⦌)) (hd 1)).mpr hτ₁

/-- **`RTop^ét` admits small coproducts.** This is step (a) of the proof of HTT Theorem
6.3.5.13. -/
theorem admitsSmallCoproducts_rTopEt :
    AdmitsSmallCoproducts.{u} (rTopEt.{u} : SSet.{u + 2}) := fun _ _ X ↦ by
  obtain ⟨q, h, hq, -⟩ := exists_isCoproductDiagram_rTopEt X
  exact ⟨q, h, hq⟩

/-- **The inclusion `RTop^ét ⟶ RTop` preserves small coproducts.** -/
theorem preservesSmallCoproducts_rTopEt_ι :
    PreservesSmallCoproducts.{u} (rTopEt.{u}.ι) := fun A _ q hq ↦ by
  have := quasicategory_rTop.{u}
  obtain ⟨q', h, hq', hι⟩ := exists_isCoproductDiagram_rTopEt fun a ↦
    (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)
  refine isColimitDiagram_comp_of_same_base _ hq' hq ?_ hι
  rw [h]
  exact discreteNerve_hom_ext_of_vertices fun a ↦ (discreteDiagram_app_zero
    (fun a ↦ (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)) a).symm

end

end HigherToposTheory
