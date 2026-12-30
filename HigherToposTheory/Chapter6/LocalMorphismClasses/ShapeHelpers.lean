module

public import HigherToposTheory.Chapter6.LocalMorphismClasses.Core
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter4.FullKappaSmallColimits

import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.ColimitTransformations
import all HigherToposTheory.Chapter4.KappaSmallColimits
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.UndercategoryVertexChange
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Shape helpers and base cases for local morphism classes

Smallness instances, edge classifications for `Λ[2, 0]`, `Δ[1] ⊗ Δ[1]`, and `K^▷`, the comparison
lemma on `K ⋆ Δ[1]`, the initial-arrow Cartesian lemma (HTT Lemma 6.1.3.6), the forward direction
of HTT Lemma 6.1.3.7(3), and the base cases `⊥`, `Δ[n]`, `Λ[2, 0]` of colimit descent.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory.LocalMorphismClasses

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Smallness instances -/

/-- The nerve of a discrete category on a `w`-small type is degreewise `w`-small. -/
instance small_nerve_discrete (I : Type u) [Small.{w} I] :
    FunctorToTypes.Small.{w} (nerve (Discrete I)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ n =>
  exact small_of_injective (f := fun s : (nerve (Discrete I)).obj (op ⦋n⦌) ↦ (s.obj 0).as)
    fun s t h ↦ ComposableArrows.ext (fun i ↦ by
      have hs := Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le i)))
      have ht := Discrete.eq_of_hom (t.map (homOfLE (Fin.zero_le i)))
      exact Discrete.ext (hs.symm.trans (h.trans ht))) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The pushout horn `Λ[2, 0]` is degreewise `w`-small for every universe `w`. -/
instance small_horn20 : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := by
  rintro ⟨d⟩
  have h : Function.Injective (((Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι).app (op d)) :=
    (mono_iff_injective _).1 inferInstance
  let : Finite ((Δ[2] : SSet.{u}).obj (op d)) := inferInstance
  let : Finite ((Λ[2, 0] : SSet.{u}).obj (op d)) := Finite.of_injective _ h
  infer_instance

/-- Every finite simplicial set is degreewise `w`-small for every universe `w`. -/
theorem small_of_finite (K : SSet.{u}) [K.Finite] : FunctorToTypes.Small.{w} K := by
  rintro ⟨_⟩
  infer_instance

/-- Every subcomplex of a degreewise `w`-small simplicial set is degreewise `w`-small. -/
theorem small_subcomplex {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (A : K.Subcomplex) :
    FunctorToTypes.Small.{w} (A : SSet.{u}) := fun _ ↦
  small_of_injective (f := Subtype.val) Subtype.val_injective

/-- The spine `natSpine` of `N(ℕ)` is degreewise `w`-small for every universe `w`. -/
instance small_natSpine : FunctorToTypes.Small.{w} (natSpine.{u} : SSet.{u}) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ n =>
  let f : (natSpine.{u} : SSet.{u}) _⦋n⦌ → (Fin (n + 1) → ℕ) := fun x i ↦ (x.1.obj i).down
  have hf : Function.Injective f := fun x y h ↦ Subtype.ext
    (ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (fun _ _ ↦ Subsingleton.elim _ _))
  exact small_of_injective hf

/-- A coproduct of a `w`-small family of degreewise `w`-small simplicial sets is degreewise
`w`-small. -/
theorem small_sigma {A : Type u} [Small.{w} A] {K : A → SSet.{u}}
    (hK : ∀ a, FunctorToTypes.Small.{w} (K a)) : FunctorToTypes.Small.{w} (∐ K) := by
  intro d
  let e : (∐ K).obj d ≅ (Σ a : A, (K a).obj d) :=
    PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) K ≪≫
      Types.coproductIso (fun a ↦ (K a).obj d)
  have : ∀ a, Small.{w} ((K a).obj d) := fun a ↦ hK a d
  exact small_of_injective (f := e.hom) (mono_iff_injective e.hom |>.1 inferInstance)

/-! ### Edge classifications for discrete nerves, `Λ[2, 0]`, `Δ[1] ⊗ Δ[1]`, and `K^▷` -/

/-- Every map out of `nerve (Discrete I)` into `Fun(Δ¹, X)` is a Cartesian transformation. -/
theorem isCartesianTransformation_of_discreteNerve {X : SSet.{u}} [X.Quasicategory]
    {I : Type u} (f : nerve (Discrete I) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    IsCartesianTransformation f := by
  intro e
  let v : (nerve (Discrete I)) _⦋0⦌ := ComposableArrows.mk₀ ((SSet.yonedaEquiv e).obj 0)
  have he : e = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    have h0 := Discrete.eq_of_hom ((SSet.yonedaEquiv e).map (homOfLE (Fin.zero_le i)))
    have h1 : (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ nerve (Discrete I))).obj i =
        (SSet.yonedaEquiv e).obj 0 := rfl
    exact (Discrete.ext h0.symm).trans h1.symm
  rw [he, SSet.const_comp]
  exact isLimitDiagram_arrowCoherentSquare_of_isIso _
    (ColimitTransformation.isIso_homMk_const _ _ rfl)

/-- Every endomorphism of `Δ[1]` is constant at `0`, constant at `1`, or the identity. -/
theorem interval_end_cases (f : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    f = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∨
    f = SSet.const (stdSimplex.obj₀Equiv.symm 1) ∨
    f = 𝟙 (Δ[1] : SSet.{u}) := by
  let g := stdSimplex.objEquiv (SSet.yonedaEquiv f)
  have hle : g.toOrderHom 0 ≤ g.toOrderHom 1 := g.toOrderHom.monotone (by decide)
  have hExt (h : (Δ[1] : SSet.{u}) ⟶ Δ[1])
      (h0 : (stdSimplex.objEquiv (SSet.yonedaEquiv h)).toOrderHom 0 = g.toOrderHom 0)
      (h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv h)).toOrderHom 1 = g.toOrderHom 1) : f = h := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i
    fin_cases i
    · exact congrArg Fin.val h0.symm
    · exact congrArg Fin.val h1.symm
  match ha : g.toOrderHom 0, hb : g.toOrderHom 1 with
  | ⟨0, _⟩, ⟨0, _⟩ => exact Or.inl (hExt _ (by rw [ha]; rfl) (by rw [hb]; rfl))
  | ⟨1, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inl (hExt _ (by rw [ha]; rfl) (by rw [hb]; rfl)))
  | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inr (hExt _ (by rw [ha]; rfl) (by rw [hb]; rfl)))
  | ⟨1, _⟩, ⟨0, _⟩ => simp [ha, hb] at hle

/-- Every edge of `Λ[2, 0]` is either constant, `horn₂₀.ι₀₁`, or `horn₂₀.ι₀₂`. -/
theorem horn20_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u})) :
    (∃ v, e = SSet.const v) ∨ e = horn₂₀.ι₀₁ ∨ e = horn₂₀.ι₀₂ := by
  let s : (Δ[2] : SSet.{u}) _⦋1⦌ :=
    SSet.yonedaEquiv (e ≫ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι)
  let f := stdSimplex.objEquiv s
  have hle : f.toOrderHom 0 ≤ f.toOrderHom 1 := f.toOrderHom.monotone (by decide)
  have hmem : s ∈ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
    dsimp only [s]
    rw [SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv e).property
  have hnot12 : ¬ (f.toOrderHom 0 = 1 ∧ f.toOrderHom 1 = 2) := by
    rintro ⟨h0, h1⟩
    rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hmem
    rcases hmem with ⟨⟨j, hj0⟩, hjmem⟩
    have hjrange : j ∉ Set.range f.toOrderHom := by
      simpa [SSet.stdSimplex.face_obj, f] using hjmem
    fin_cases j
    · exact hj0 rfl
    · exact hjrange ⟨0, h0⟩
    · exact hjrange ⟨1, h1⟩
  have hExt (g : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}))
      (h0 : (stdSimplex.objEquiv (SSet.yonedaEquiv
        (g ≫ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι))).toOrderHom 0 = f.toOrderHom 0)
      (h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv
        (g ≫ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι))).toOrderHom 1 = f.toOrderHom 1) :
      e = g := by
    apply (cancel_mono (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι).1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i
    fin_cases i
    · exact congrArg Fin.val h0.symm
    · exact congrArg Fin.val h1.symm
  have hConst (heq : f.toOrderHom 1 = f.toOrderHom 0) :
      ∃ v, e = SSet.const v := by
    let v := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hv : ∀ i : Fin 2, (stdSimplex.objEquiv (SSet.yonedaEquiv
        (SSet.const v ≫ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι))).toOrderHom i =
        f.toOrderHom 0 := fun i ↦ by
      have hv0 : ((Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι.app (op ⦋0⦌) v) =
          stdSimplex.obj₀Equiv.symm (f.toOrderHom 0) := by
        have h1 : (stdSimplex.δ (1 : Fin 2) ≫ e ≫ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι) =
            SSet.yonedaEquiv.symm ((Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι.app (op ⦋0⦌) v) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
            show SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
              stdSimplex.obj₀Equiv.symm 0 by apply stdSimplex.obj₀Equiv.injective; rfl]
          rfl
        have h2 := congrArg (fun g ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv g)) h1
        rw [Equiv.apply_symm_apply] at h2
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply, ← h2, stdSimplex.yonedaEquiv_δ_comp]
        rfl
      rw [SSet.const_comp, hv0]
      rfl
    exact ⟨v, hExt (SSet.const v) (hv 0) ((hv 1).trans heq.symm)⟩
  match ha : f.toOrderHom 0, hb : f.toOrderHom 1 with
  | ⟨0, _⟩, ⟨0, _⟩ => exact Or.inl (hConst (hb.trans ha.symm))
  | ⟨1, _⟩, ⟨1, _⟩ => exact Or.inl (hConst (hb.trans ha.symm))
  | ⟨2, _⟩, ⟨2, _⟩ => exact Or.inl (hConst (hb.trans ha.symm))
  | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inl (hExt horn₂₀.ι₀₁ (by rw [ha]; rfl) (by rw [hb]; rfl)))
  | ⟨0, _⟩, ⟨2, _⟩ => exact Or.inr (Or.inr (hExt horn₂₀.ι₀₂ (by rw [ha]; rfl) (by rw [hb]; rfl)))
  | ⟨1, _⟩, ⟨2, _⟩ => exact (hnot12 ⟨ha, hb⟩).elim
  | ⟨1, _⟩, ⟨0, _⟩ => simp [ha, hb] at hle
  | ⟨2, _⟩, ⟨0, _⟩ => simp [ha, hb] at hle
  | ⟨2, _⟩, ⟨1, _⟩ => simp [ha, hb] at hle

/-- Every edge of `Δ[1] ⊗ Δ[1]` is constant, one of the four boundary edges, or the diagonal
`lift (𝟙 Δ[1]) (𝟙 Δ[1])`. -/
theorem square_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    (∃ v, e = SSet.const v) ∨
    e = squareHorizontal 0 ∨ e = squareHorizontal 1 ∨
    e = squareVertical 0 ∨ e = squareVertical 1 ∨
    e = lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
  have hConst (a b : Fin 2)
      (h1 : e ≫ fst (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm a))
      (h2 : e ≫ snd (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm b)) :
      e = SSet.const (squareShapeVertex a b) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [h1, SSet.const_comp]; rfl
    · rw [h2, SSet.const_comp]; rfl
  rcases interval_end_cases (e ≫ fst (Δ[1] : SSet.{u}) Δ[1]) with h1 | h1 | h1 <;>
    rcases interval_end_cases (e ≫ snd (Δ[1] : SSet.{u}) Δ[1]) with h2 | h2 | h2
  · exact Or.inl ⟨squareShapeVertex 0 0, hConst 0 0 h1 h2⟩
  · exact Or.inl ⟨squareShapeVertex 0 1, hConst 0 1 h1 h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by apply CartesianMonoidalCategory.hom_ext <;> simp [squareVertical, h1, h2]))))
  · exact Or.inl ⟨squareShapeVertex 1 0, hConst 1 0 h1 h2⟩
  · exact Or.inl ⟨squareShapeVertex 1 1, hConst 1 1 h1 h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by apply CartesianMonoidalCategory.hom_ext <;> simp [squareVertical, h1, h2])))))
  · exact Or.inr (Or.inl (by apply CartesianMonoidalCategory.hom_ext <;> simp [squareHorizontal, h1, h2]))
  · exact Or.inr (Or.inr (Or.inl (by apply CartesianMonoidalCategory.hom_ext <;> simp [squareHorizontal, h1, h2])))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by apply CartesianMonoidalCategory.hom_ext <;> simp [h1, h2])))))

/-- On the cone point, `horn20RightConeIsoSquare.hom` evaluates to `squareShapeVertex 1 1`. -/
theorem horn20RightConeIsoSquare_vertex :
    horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌) (simplicialRightConeVertex (Λ[2, 0] : SSet.{u})) =
      squareShapeVertex 1 1 := by
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    horn20RightConeIsoSquare_hom_inr.{u}
  have h1 : (squareIsoNerve.{u}.hom.app (op ⦋0⦌))
      (horn20RightConeIsoSquare.hom.app (op ⦋0⦌) (simplicialRightConeVertex (Λ[2, 0] : SSet.{u}))) =
      (squareIsoNerve.{u}.hom.app (op ⦋0⦌)) (squareShapeVertex 1 1) := by
    have hL : (squareIsoNerve.{u}.hom.app (op ⦋0⦌))
        (horn20RightConeIsoSquare.hom.app (op ⦋0⦌) (simplicialRightConeVertex (Λ[2, 0] : SSet.{u}))) =
        SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] ≫
          horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [hL, horn20RightConeIsoSquare_hom_inr.{u}]
    exact ComposableArrows.ext₀ rfl
  exact (mono_iff_injective (squareIsoNerve.{u}.hom.app (op ⦋0⦌)) |>.1 inferInstance) h1

/-- Every vertex of `Λ[2, 0]` maps under `simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom`
to `(0,0)`, `(1,0)`, or `(0,1)`. -/
theorem horn20_base_vertex_cases (k : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) k =
      squareShapeVertex 0 0 ∨
    (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) k =
      squareShapeVertex 1 0 ∨
    (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) k =
      squareShapeVertex 0 1 := by
  obtain ⟨v, hv⟩ := k
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, hv⟩)
    horn20RightConeIsoSquare_hom_inl.{u}
  have hinj := (mono_iff_injective (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1 inferInstance
  fin_cases i
  · exact Or.inl (hinj (h.trans (ComposableArrows.ext₀ rfl)))
  · exact Or.inr (Or.inl (hinj (h.trans (ComposableArrows.ext₀ rfl))))
  · exact Or.inr (Or.inr (hinj (h.trans (ComposableArrows.ext₀ rfl))))

/-- The `squareHorizontal 0` and `squareVertical 0` edges of a square correspond to `horn₂₀.ι₀₁`
and `horn₂₀.ι₀₂` along `horn20RightConeIsoSquare`. -/
theorem horn20_base_edges :
    horn₂₀.ι₀₁.{u} ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom = squareHorizontal 0 ∧
    horn₂₀.ι₀₂.{u} ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom = squareVertical 0 :=
  ⟨DisjointCoproductPullback.squareBase_first, DisjointCoproductPullback.squareBase_second⟩

/-- **Forward direction of HTT Lemma 6.1.3.7(3):** Every local morphism class is stable under
`w`-small coproducts and under Cartesian pushouts in `Fun(Δ¹, X)`. -/
theorem IsLocalMorphismClass.coproductAndPushoutDescent {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsLocalMorphismClass.{u, w} S) :
    IsCoproductAndPushoutDescentArrowClass.{u, w} S := by
  refine ⟨?_, ?_⟩
  · intro I _ α h₀ h₁ hMem
    refine (hS.2 (nerve (Discrete I)) α h₀ h₁
      (isCartesianTransformation_of_discreteNerve _) fun k ↦ ?_).2
    obtain ⟨⟨i⟩, rfl⟩ := nerveVertex_surjective k
    exact hMem i
  · intro σ hσ hNorth hWest h00 h10 h01
    let α := horn20RightConeIsoSquare.hom ≫ σ
    obtain ⟨h₀, h₁⟩ := (isColimitDiagram_arrow_iff hColim α).1 hσ
    have hCartBase : IsCartesianTransformation
        (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u}) ≫ α) := by
      rw [isCartesianTransformation_iff_cartesianEdges]
      intro e
      rcases horn20_edge_cases e with ⟨v, rfl⟩ | rfl | rfl
      · rw [SSet.const_comp, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
        exact isLimitDiagram_arrowCoherentSquare_of_isIso _
          (ColimitTransformation.isIso_homMk_const _ _ rfl)
      · change IsCartesianEdge (arrowEndpoint X 1)
          ((horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ σ)
        rw [horn20_base_edges.1]
        exact hNorth
      · change IsCartesianEdge (arrowEndpoint X 1)
          ((horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ σ)
        rw [horn20_base_edges.2]
        exact hWest
    have hMemBase : ∀ k : (Λ[2, 0] : SSet.{u}) _⦋0⦌,
        arrowVertexEquiv X ((simplicialRightConeDiagram.app _ ≫ α).app (op ⦋0⦌) k) ∈ S := fun k ↦ by
      change arrowVertexEquiv X (σ.app (op ⦋0⦌)
        ((simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) k)) ∈ S
      rcases horn20_base_vertex_cases k with h | h | h <;> rw [h]
      · exact h00
      · exact h10
      · exact h01
    obtain ⟨hCartAll, hApex⟩ := hS.2 (Λ[2, 0] : SSet.{u}) α h₀ h₁ hCartBase hMemBase
    have hCartAll' := (isCartesianTransformation_iff_cartesianEdges α).1 hCartAll
    refine ⟨?_, ?_, ?_⟩
    · have := hCartAll' (squareHorizontal 1 ≫ horn20RightConeIsoSquare.inv)
      rwa [Category.assoc, Iso.inv_hom_id_assoc] at this
    · have := hCartAll' (squareVertical 1 ≫ horn20RightConeIsoSquare.inv)
      rwa [Category.assoc, Iso.inv_hom_id_assoc] at this
    · have hV : horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌)
          (simplicialRightConeVertex (Λ[2, 0] : SSet.{u})) = squareShapeVertex 1 1 :=
        horn20RightConeIsoSquare_vertex
      change arrowVertexEquiv X (σ.app (op ⦋0⦌) (horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
        (simplicialRightConeVertex (Λ[2, 0] : SSet.{u})))) ∈ S at hApex
      rwa [hV] at hApex

/-! ### Radial edges of right cones and key Cartesian-edge criteria -/

/-- The radial edge from a base vertex `k : K _⦋0⦌` to the cone point of `K^▷`. -/
def coneRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{u}))

/-- Source of `coneRadialEdge K k`. -/
theorem δ_one_coneRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ coneRadialEdge K k =
      SSet.yonedaEquiv.symm k ≫ simplicialJoinInl K Δ[0] := by
  dsimp only [coneRadialEdge]
  rw [← Category.assoc, show stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl Δ[0] Δ[0] by
    apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)]
  exact simplicialJoinInl_naturality (SSet.yonedaEquiv.symm k) (𝟙 (Δ[0] : SSet.{u}))

/-- Target of `coneRadialEdge K k`. -/
theorem δ_zero_coneRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ coneRadialEdge K k = simplicialJoinInr K Δ[0] := by
  dsimp only [coneRadialEdge]
  rw [← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr Δ[0] Δ[0] by
    apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)]
  change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
    simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
    simplicialJoinInr K Δ[0]
  simpa only [Category.id_comp] using
    simplicialJoinInr_naturality (SSet.yonedaEquiv.symm k) (𝟙 (Δ[0] : SSet.{u}))

/-- Naturality of `coneRadialEdge` along a map of simplicial sets `f : K ⟶ L`. -/
theorem coneRadialEdge_naturality {K L : SSet.{u}} (f : K ⟶ L) (k : K _⦋0⦌) :
    coneRadialEdge K k ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      coneRadialEdge L (f.app (op ⦋0⦌) k) := by
  have hmap : SSet.yonedaEquiv.symm k ≫ f = SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) k) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
    (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) k) ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  rw [← Functor.map_comp, prod_comp, Category.id_comp, hmap]

/-- Every edge of `K^▷` either lies in `K`, is constant at the cone vertex, or is a radial edge
`coneRadialEdge K k`. -/
theorem rightCone_edge_cases (K : SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K) :
    (∃ e₀ : (Δ[1] : SSet.{u}) ⟶ K, e = e₀ ≫ simplicialJoinInl K Δ[0]) ∨
    e = SSet.const (simplicialRightConeVertex K) ∨
    ∃ k : K _⦋0⦌, e = coneRadialEdge K k := by
  let e' : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K Δ[0] := e
  let c := DiagramDecomposition.concreteJoinIso K (Δ[0] : SSet.{u})
  let s := SSet.yonedaEquiv (e' ≫ c.hom)
  rcases hs : s with ⟨sh, hsh, d⟩
  cases sh with
  | leftOnly n =>
    have hn : n = 1 := Nat.succ.inj hsh
    subst hn
    refine Or.inl ⟨SSet.yonedaEquiv.symm d, ?_⟩
    apply (cancel_mono c.hom).1
    change e' ≫ c.hom = (SSet.yonedaEquiv.symm d ≫ simplicialJoinInl K Δ[0]) ≫ c.hom
    rw [Category.assoc, show simplicialJoinInl K Δ[0] ≫ c.hom = DiagramDecomposition.concreteJoinInl
      from DiagramDecomposition.simplicialJoinInl_concreteJoinComparison]
    apply SSet.yonedaEquiv.injective
    change s = _
    rw [hs, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  | rightOnly n =>
    simp only [DiagramDecompositionRetraction.Assembly.Shape.total,
      DiagramDecompositionRetraction.Assembly.Shape.frontCount,
      DiagramDecompositionRetraction.Assembly.Shape.backCount] at hsh
    have hn : n = 1 := by omega
    subst hn
    refine Or.inr (Or.inl ?_)
    apply (cancel_mono c.hom).1
    apply SSet.yonedaEquiv.injective
    have hConst : SSet.yonedaEquiv ((SSet.const (simplicialRightConeVertex K) :
        (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K) ≫ c.hom) =
        ⟨.rightOnly 1, rfl, SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0))⟩ := by
      have hV : (SSet.const (simplicialRightConeVertex K) :
          (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K) ≫ c.hom =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫
            DiagramDecomposition.concreteJoinInr := by
        rw [← DiagramDecomposition.simplicialJoinInr_concreteJoinComparison, ← Category.assoc]
        congr 1; rw [SSet.const_comp]
        congr 1
        unfold simplicialRightConeVertex
        rw [← show SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 from
          stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _),
          ← SSet.yonedaEquiv_comp, Category.id_comp]
        rfl
      rw [hV, SSet.yonedaEquiv_comp]; rfl
    change s = _
    rw [hConst]
    have hd : d = SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
    subst hd
    exact hs
  | mixed p q =>
    change (p + 1) + (q + 1) = 2 at hsh
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    refine Or.inr (Or.inr ⟨d.1, ?_⟩)
    apply (cancel_mono c.hom).1
    change e' ≫ c.hom = coneRadialEdge K d.1 ≫ c.hom
    have hU := DiagramDecomposition.uniqueMixedSimplices_concreteJoin
      (L := K) (Y := (Δ[0] : SSet.{u})) (SSet.yonedaEquiv.symm d.1) (𝟙 (Δ[0] : SSet.{u}))
    have hinl0 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
        (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    have hinr0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
        (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    have hEc : e' ≫ c.hom = SSet.yonedaEquiv.symm s := (Equiv.eq_symm_apply SSet.yonedaEquiv).2 rfl
    refine hU.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h1 := SSet.yonedaEquiv_symm_naturality_left
        (X := DiagramDecomposition.concreteJoin K (Δ[0] : SSet.{u}))
        (f := AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) s
      rw [hEc]
      refine h1.trans ?_
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, hs, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine (DiagramDecomposition.CutFamily.Simplex.restrict_inl_mixed
        (D := DiagramDecomposition.joinFamily K Δ[0]) d hsh).trans ?_
      change DiagramDecomposition.CutFamily.Simplex.mk
        (D := DiagramDecomposition.joinFamily K Δ[0]) (.leftOnly 0) rfl (K.map (𝟙 ⦋0⦌).op d.1) = _
      rw [op_id, Functor.map_id_apply]; rfl
    · have h1 := SSet.yonedaEquiv_symm_naturality_left
        (X := DiagramDecomposition.concreteJoin K (Δ[0] : SSet.{u}))
        (f := AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) s
      rw [hEc, Category.id_comp]
      refine h1.trans ?_
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, hs]
      refine (DiagramDecomposition.CutFamily.Simplex.restrict_inr_mixed
        (D := DiagramDecomposition.joinFamily K Δ[0]) d hsh).trans ?_
      have hd2 : d.2 = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      change DiagramDecomposition.CutFamily.Simplex.mk
        (D := DiagramDecomposition.joinFamily K Δ[0]) (.rightOnly 0) rfl
        ((Δ[0] : SSet.{u}).map (𝟙 ⦋0⦌).op d.2) = _
      rw [op_id, Functor.map_id_apply, hd2]; rfl
    · rw [hinl0, ← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
      exact congrArg (SSet.yonedaEquiv.symm d.1 ≫ ·)
        DiagramDecomposition.simplicialJoinInl_concreteJoinComparison
    · rw [hinr0, ← Category.assoc, δ_zero_coneRadialEdge, Category.id_comp]
      exact DiagramDecomposition.simplicialJoinInr_concreteJoinComparison

/-- An edge `e : Δ[1] ⟶ K^▷` whose `1`-face is `k ≫ inl` and whose `0`-face is `inr` equals
`coneRadialEdge K k`. -/
theorem eq_coneRadialEdge_of_faces {K : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K)
    (k : K _⦋0⦌)
    (h1 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm k ≫ simplicialJoinInl K Δ[0])
    (h0 : stdSimplex.δ (0 : Fin 2) ≫ e = simplicialJoinInr K Δ[0]) :
    e = coneRadialEdge K k := by
  rcases rightCone_edge_cases K e with ⟨e₀, rfl⟩ | rfl | ⟨w, rfl⟩
  · exfalso
    have hc := congrArg (fun f ↦ (f ≫ DiagramDecomposition.concreteJoinComparison K Δ[0]).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) h0
    rw [Category.assoc, Category.assoc, DiagramDecomposition.simplicialJoinInl_concreteJoinComparison,
      DiagramDecomposition.simplicialJoinInr_concreteJoinComparison] at hc
    cases congrArg (·.shape) hc
  · exfalso
    have hc := congrArg (fun f ↦ (f ≫ DiagramDecomposition.concreteJoinComparison K Δ[0]).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) h1
    rw [SSet.comp_const] at hc
    have hR : ((SSet.const (simplicialRightConeVertex K) : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) ≫
        DiagramDecomposition.concreteJoinComparison K Δ[0]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
        DiagramDecomposition.concreteJoinInr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      have hEq : (SSet.const (simplicialRightConeVertex K) : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) =
          simplicialJoinInr K Δ[0] := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]; rfl
      rw [hEq, DiagramDecomposition.simplicialJoinInr_concreteJoinComparison]
    rw [Category.assoc, DiagramDecomposition.simplicialJoinInl_concreteJoinComparison] at hc
    cases congrArg (·.shape) (hR.symm.trans hc)
  · rw [δ_one_coneRadialEdge] at h1
    have hc := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ DiagramDecomposition.concreteJoinComparison K Δ[0])) h1
    rw [Category.assoc, Category.assoc,
      DiagramDecomposition.simplicialJoinInl_concreteJoinComparison,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hc
    have hw : w = k := by
      change (⟨.leftOnly 0, rfl, w⟩ : (DiagramDecomposition.concreteJoin K (Δ[0] : SSet.{u})) _⦋0⦌) =
        ⟨.leftOnly 0, rfl, k⟩ at hc
      cases hc; rfl
    rw [hw]

/-- A cone `α : K^▷ ⟶ Fun(Δ¹, X)` is a Cartesian transformation if and only if its base `α|_K`
is Cartesian and every radial edge `coneRadialEdge K k ≫ α` is Cartesian. -/
theorem isCartesianTransformation_rightCone_of_radial {X : SSet.{u}} [X.Quasicategory] {K : SSet.{u}}
    {α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hBase : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α))
    (hRad : ∀ k : K _⦋0⦌, IsCartesianEdge (arrowEndpoint X 1) (coneRadialEdge K k ≫ α)) :
    IsCartesianTransformation α := by
  intro e
  rcases rightCone_edge_cases K e with ⟨e₀, rfl⟩ | rfl | ⟨k, rfl⟩
  · rw [Category.assoc]; exact hBase e₀
  · rw [SSet.const_comp]
    exact isLimitDiagram_arrowCoherentSquare_of_isIso _
      (ColimitTransformation.isIso_homMk_const _ _ rfl)
  · exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 (hRad k)

/-- **Key comparison lemma:** Given `c : K ⋆ Δ[1] ⟶ Fun(Δ¹, X)` whose `K ⋆ {0}` restriction is a
colimit diagram and whose `K ⋆ {1}` restriction is a Cartesian transformation, the comparison edge
`c|_{Δ[1]}` between the cone points is a Cartesian edge for `arrowEndpoint X 1`. -/
theorem isCartesianEdge_of_colimitCone_comparison {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (c : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h0 : IsColimitDiagram (joinIntervalConeInclusion K 0 ≫ c))
    (h1 : IsCartesianTransformation (joinIntervalConeInclusion K 1 ≫ c)) :
    IsCartesianEdge (arrowEndpoint X 1) (simplicialJoinInr K Δ[1] ≫ c) := by
  have hColimInf : ∀ (L : SSet.{u}) [FunctorToTypes.Small.{w} L] (d : L ⟶ X),
      ∃ q, IsInfinityColimit d q := fun L _ d ↦ by
    obtain ⟨q, hq, hcol⟩ := @hColim L inferInstance d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hUniv5 := (hasSmallUniversalColimits_tfae hPb hColimInf).out 1 5 |>.1 hUniv
  obtain ⟨θ, hθ1, hθt, hθCart⟩ :=
    exists_cartesianTransformation_joinInterval hPb (joinIntervalConeInclusion K 1 ≫ c) h1
      (c ≫ arrowEndpoint X 1) (Category.assoc _ _ _).symm
  have h0Target : IsColimitDiagram ((joinIntervalConeInclusion K 0 ≫ c) ≫ arrowEndpoint X 1) :=
    ((isColimitDiagram_arrow_iff hColim _).1 h0).2
  have hθ0Target : IsColimitDiagram ((joinIntervalConeInclusion K 0 ≫ θ) ≫ arrowEndpoint X 1) := by
    have hEq : (joinIntervalConeInclusion K 0 ≫ θ) ≫ arrowEndpoint X 1 =
        (joinIntervalConeInclusion K 0 ≫ c) ≫ arrowEndpoint X 1 := by
      rw [Category.assoc, hθt, ← Category.assoc]
    exact (congrArg (fun q : simplicialRightCone K ⟶ X ↦ IsColimitDiagram q) hEq).mpr h0Target
  have hθ0Cart : IsCartesianTransformation (joinIntervalConeInclusion K 0 ≫ θ) := hθCart.precomp _
  have hθ0Source : IsColimitDiagram ((joinIntervalConeInclusion K 0 ≫ θ) ≫ arrowEndpoint X 0) :=
    hUniv5 K _ hθ0Cart hθ0Target
  have hθ0Colim : IsColimitDiagram (joinIntervalConeInclusion K 0 ≫ θ) :=
    (isColimitDiagram_arrow_iff hColim _).2 ⟨hθ0Source, hθ0Target⟩
  let E := (ihom (Δ[1] : SSet.{u})).obj X
  let : E.Quasicategory := functorSimplicialSet_quasicategory Δ[1] X
  let d : K ⟶ E := simplicialJoinInl K Δ[1] ≫ c
  have hθBase : simplicialJoinInl K Δ[1] ≫ θ = d := by
    rw [← joinIntervalConeInclusion_base K 1, Category.assoc]
    change simplicialJoinInl K Δ[0] ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ 0) ≫ θ = d
    rw [hθ1, ← Category.assoc, joinIntervalConeInclusion_base K 1]
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let ec : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory d :=
    (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨c, rfl⟩
  let eθ : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory d :=
    (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨θ, hθBase⟩
  have hBaseEq (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ E) (hq : simplicialJoinInl K Δ[1] ≫ q = d)
      (i : Fin 2) : simplicialJoinInl K Δ[0] ≫ joinIntervalConeInclusion K i ≫ q = d := by
    rw [← Category.assoc, joinIntervalConeInclusion_base K i, hq]
  have hend (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ E) (hq : simplicialJoinInl K Δ[1] ≫ q = d)
      (i : Fin 2) :
      (simplicialUndercategory d).δ i
        (SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨q, hq⟩)) =
      (simplicialUndercategoryVertexEquiv d).symm ⟨joinIntervalConeInclusion K i.rev ≫ q,
        hBaseEq q hq i.rev⟩ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialUndercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialUndercategoryHomEquiv d Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    have hrev : i.rev.rev = i := by fin_cases i <;> rfl
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ q =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i.rev.rev) ≫ q
    rw [hrev]
  let vc := (simplicialUndercategoryVertexEquiv d).symm ⟨joinIntervalConeInclusion K 0 ≫ c,
    hBaseEq c rfl 0⟩
  let vθ := (simplicialUndercategoryVertexEquiv d).symm ⟨joinIntervalConeInclusion K 0 ≫ θ,
    hBaseEq θ hθBase 0⟩
  let wv := (simplicialUndercategoryVertexEquiv d).symm ⟨joinIntervalConeInclusion K 1 ≫ c,
    hBaseEq c rfl 1⟩
  have hθw : (simplicialUndercategoryVertexEquiv d).symm ⟨joinIntervalConeInclusion K 1 ≫ θ,
      hBaseEq θ hθBase 1⟩ = wv := by congr 1; exact Subtype.ext hθ1
  let Ec : (simplicialUndercategory d).Edge vc wv :=
    Edge.mk (SSet.yonedaEquiv ec) (hend c rfl 1) (hend c rfl 0)
  let Eθ : (simplicialUndercategory d).Edge vθ wv :=
    Edge.mk (SSet.yonedaEquiv eθ) (hend θ hθBase 1) ((hend θ hθBase 0).trans hθw)
  have hvcInit : IsInfinityColimit d vc := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact h0
  have hvθInit : IsInfinityColimit d vθ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hθ0Colim
  obtain ⟨hIc⟩ := (IsInfinityColimit.isHInitial hvcInit).isInitial_homotopyCategory
  obtain ⟨hIθ⟩ := (IsInfinityColimit.isHInitial hvθInit).isInitial_homotopyCategory
  let uIso := hIc.uniqueUpToIso hIθ
  have hComm : HomotopyCategory.homMk Ec = uIso.hom ≫ HomotopyCategory.homMk Eθ := hIc.hom_ext _ _
  let ρ := simplicialUndercategoryProjection d
  have hProjEdge (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ E)
      (hq : simplicialJoinInl K Δ[1] ≫ q = d) :
      ρ.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨q, hq⟩)) =
        SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ q) := by
    rw [← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  have hMapComm := congrArg (mapHomotopyCategory ρ).map hComm
  rw [Functor.map_comp] at hMapComm
  have : InnerFibration (arrowEndpoint X 1) := hPb.innerFibration
  have hCartθ : SliceClassification.IsCartesianHom (arrowEndpoint X 1)
      ((mapHomotopyCategory ρ).map (HomotopyCategory.homMk Eθ)) := by
    rw [show (mapHomotopyCategory ρ).map (HomotopyCategory.homMk Eθ) =
        HomotopyCategory.homMk (Eθ.map ρ) from rfl, SliceClassification.isCartesianHom_homMk_iff]
    have hEq : SSet.yonedaEquiv.symm (Eθ.map ρ).edge = simplicialJoinInr K Δ[1] ≫ θ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.map_edge]
      exact hProjEdge θ hθBase
    rw [hEq]
    exact (isCartesianTransformation_iff_cartesianEdges θ).1 hθCart (simplicialJoinInr K Δ[1])
  have hCartIso : SliceClassification.IsCartesianHom (arrowEndpoint X 1)
      ((mapHomotopyCategory ρ).map uIso.hom) :=
    SliceClassification.isCartesianHom_of_isIso
      (inferInstance : IsIso ((mapHomotopyCategory ρ).map uIso.hom))
  have hCartc : SliceClassification.IsCartesianHom (arrowEndpoint X 1)
      ((mapHomotopyCategory ρ).map (HomotopyCategory.homMk Ec)) := by
    rw [hMapComm]
    exact (SliceClassification.IsCartesianHom.comp_iff hCartθ).2 hCartIso
  rw [show (mapHomotopyCategory ρ).map (HomotopyCategory.homMk Ec) =
      HomotopyCategory.homMk (Ec.map ρ) from rfl,
    SliceClassification.isCartesianHom_homMk_iff] at hCartc
  have hEqc : SSet.yonedaEquiv.symm (Ec.map ρ).edge = simplicialJoinInr K Δ[1] ≫ c := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.map_edge]
    exact hProjEdge c rfl
  rwa [hEqc] at hCartc

/-- **Consequence of HTT Lemma 6.1.3.6 (`isInitial_of_edge_to_isInitial`):**
Any morphism in `Fun(Δ¹, X)` whose source arrow connects two initial objects of `X` is a Cartesian
edge for `arrowEndpoint X 1`. -/
theorem isCartesianEdge_of_initial_source_target {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hSrcInit : LeanFormalizations.Quasicategories.IsInitial X
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 0)))
    (hTgtInit : LeanFormalizations.Quasicategories.IsInitial X
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 1))) :
    IsCartesianEdge (arrowEndpoint X 1) F := by
  have : InnerFibration (arrowEndpoint X 1) := hPb.innerFibration
  obtain ⟨G, hGt, hGb, hGCart⟩ := hPb.2 (F ≫ arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 2) ≫ F)
    (Category.assoc _ _ _)
  obtain ⟨t, ht0, ht1, htq⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint X 1) hGCart hGt hGb
  have hG0SrcInit : LeanFormalizations.Quasicategories.IsInitial X
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G ≫ arrowEndpoint X 0)) := by
    let g0 := arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G))
    have hEmptySmall : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := fun d ↦ by
      have : IsEmpty ((⊥_ SSet.{u}).obj d) := by
        exact ⟨fun x ↦ (Limits.initialIsInitial.to (nerve (Discrete PEmpty.{u + 1}))).app d x
          |>.obj 0 |>.as.elim⟩
      infer_instance
    have hU0 : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X := @hUniv (⊥_ SSet.{u}) hEmptySmall
    have hApp (i : Fin 2) :
        g0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G ≫ arrowEndpoint X i) := by
      have h1 : SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ g0) =
          g0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
        rw [SSet.yonedaEquiv_comp]; congr 1; apply stdSimplex.obj₀Equiv.injective
        fin_cases i <;> rfl
      rw [← h1]
      have h2 : stdSimplex.δ i.rev ≫ g0 = (stdSimplex.δ (1 : Fin 2) ≫ G) ≫ arrowEndpoint X i := by
        have hEnd := LeanFormalizations.Quasicategories.curry_arrowEndpoint i (uncurry (stdSimplex.δ (1 : Fin 2) ≫ G))
        rw [curry_uncurry] at hEnd
        -- Both sides are morphisms `Δ[0] ⟶ X`.
        have hEnd0 : SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ G) ≫ arrowEndpoint X i) =
            SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ g0) := by
          have hg := arrowEndpoint_of_point (stdSimplex.δ (1 : Fin 2) ≫ G) i
          rw [hg, SSet.yonedaEquiv_const, h1]
        exact SSet.yonedaEquiv.injective hEnd0.symm
      rw [h2, Category.assoc]
    rw [← hApp 0]
    exact isInitial_of_edge_to_isInitial hU0 g0 ((hApp 1).trans (by rw [hGb]) |>.symm ▸ hTgtInit)
  have hFirstIso : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t)))) := by
    rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
    intro a
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    have hEv : LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
        (Δ[1] : SSet.{u}) X (stdSimplex.obj₀Equiv.symm i) = arrowEndpoint X i := rfl
    have hEdge : ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t))).map
        (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X
          (stdSimplex.obj₀Equiv.symm i))).edge =
        SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X i) := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEv, Category.assoc]
    fin_cases i
    · have hS0 : X.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 0)) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 0) := by
        have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
          change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 2) =
            stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 1)
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, hδ,
          Category.assoc, Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 3)), ht1]
      have hS1 : X.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 0)) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G ≫ arrowEndpoint X 0) := by
        have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
          change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 2) =
            stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 0)
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, hδ,
          Category.assoc, Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), ht0]
      obtain ⟨hI0⟩ := (SimplicialMap.isHInitial_of_isInitial hSrcInit).isInitial_homotopyCategory
      obtain ⟨hI1⟩ := (SimplicialMap.isHInitial_of_isInitial hG0SrcInit).isInitial_homotopyCategory
      refine isIso_homMk_of_edge_eq
        (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 0)))
        _ hEdge.symm ?_
      have hI0' : Limits.IsInitial (HomotopyCategory.mk
          (X.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 0)))) :=
        hS0.symm ▸ hI0
      have hI1' : Limits.IsInitial (HomotopyCategory.mk
          (X.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 0)))) :=
        hS1.symm ▸ hI1
      have hEqHom : HomotopyCategory.homMk
          (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 0))) =
          (hI0'.uniqueUpToIso hI1').hom := hI0'.hom_ext _ _
      rw [hEqHom]
      infer_instance
    · have hEdge1 : ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t))).map
          (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X
            (stdSimplex.obj₀Equiv.symm 1))).edge =
          SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 1) := hEdge
      rw [htq, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc] at hEdge1
      exact ColimitTransformation.isIso_homMk_const
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 1)) _ (by
          change ((Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t))).map
            (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X
              (stdSimplex.obj₀Equiv.symm 1))).edge = _
          rw [hEdge1]
          conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply
            (stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 1),
            SSet.yonedaEquiv_symm_zero, SSet.comp_const])
  have hFirstCart : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (2 : Fin 3) ≫ t) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2
      (isLimitDiagram_arrowCoherentSquare_of_isIso _ hFirstIso)
  have hLastCart : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 3) ≫ t) := by
    rwa [ht0]
  simpa only [ht1] using
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint X 1) t hLastCart).1 hFirstCart

/-! ### `DescendsAt` and base cases (`⊥`, `Δ[n]`, `Λ[2, 0]`) -/

/-- Colimit descent tested on a single shape `K`. -/
def DescendsAt {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) (K : SSet.{u}) : Prop :=
  ∀ α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
    IsColimitDiagram (α ≫ arrowEndpoint X 0) →
    IsColimitDiagram (α ≫ arrowEndpoint X 1) →
    IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
    (∀ k : K _⦋0⦌, arrowVertexEquiv X
      ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k) ∈ S) →
    IsCartesianTransformation α ∧
      arrowVertexEquiv X (α.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S

/-- Uniqueness of colimits reduces `DescendsAt S K` to exhibiting one Cartesian colimit cone. -/
theorem descendsAt_of_exists {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hPull : IsPullbackStableArrowClass S)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (hEx : ∀ p : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsCartesianTransformation p →
      (∀ k : K _⦋0⦌, arrowVertexEquiv X (p.app (op ⦋0⦌) k) ∈ S) →
      ∃ β : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
        simplicialRightConeDiagram.app K ≫ β = p ∧
        IsColimitDiagram β ∧
        IsCartesianTransformation β ∧
        arrowVertexEquiv X (β.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S) :
    DescendsAt S K := by
  intro α h₀ h₁ hCartBase hMemBase
  obtain ⟨β, hβBase, hβColim, hβCart, hβApex⟩ :=
    hEx (simplicialRightConeDiagram.app K ≫ α) hCartBase hMemBase
  have hαColim : IsColimitDiagram α := (isColimitDiagram_arrow_iff hColim α).2 ⟨h₀, h₁⟩
  let : ((ihom (Δ[1] : SSet.{u})).obj X).Quasicategory := functorSimplicialSet_quasicategory Δ[1] X
  have hHom : AreHomotopic β α := areHomotopic_of_isColimitDiagram_same_base hβColim hαColim hβBase
  refine ⟨isCartesianTransformation_of_areHomotopic hHom hβCart, ?_⟩
  have hv := homotopyCategoryIso_of_areHomotopic_point (hHom.comp_left (simplicialRightConePoint.app K))
  have hvEq (c : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) =
        c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by rw [SSet.yonedaEquiv_comp]; rfl
  obtain ⟨iso⟩ := (hvEq β ▸ hvEq α ▸ hv : Nonempty
    (HomotopyCategory.mk (β.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
     HomotopyCategory.mk (α.app (op ⦋0⦌) (simplicialRightConeVertex K))))
  exact (mem_iff_of_homotopyCategory_iso_of_pullbackStable hPull iso).1 hβApex

/-- `DescendsAt` is invariant under isomorphism of shapes. -/
theorem descendsAt_of_iso {X : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} {K L : SSet.{u}}
    (e : K ≅ L) (hK : DescendsAt S K) : DescendsAt S L := by
  intro α h₀ h₁ hCartBase hMemBase
  let eC : simplicialRightCone K ≅ simplicialRightCone L :=
    simplicialJoinBifunctor.mapIso (e.prod (Iso.refl _))
  have hInl : simplicialRightConeDiagram.app K ≫ eC.hom =
      e.hom ≫ simplicialRightConeDiagram.app L :=
    simplicialJoinInl_naturality e.hom (𝟙 (Δ[0] : SSet.{u}))
  have h₀' : IsColimitDiagram ((eC.hom ≫ α) ≫ arrowEndpoint X 0) := by
    rw [Category.assoc]
    exact (isColimitDiagram_iff_of_iso e (α ≫ arrowEndpoint X 0)).1 h₀
  have h₁' : IsColimitDiagram ((eC.hom ≫ α) ≫ arrowEndpoint X 1) := by
    rw [Category.assoc]
    exact (isColimitDiagram_iff_of_iso e (α ≫ arrowEndpoint X 1)).1 h₁
  have hCart' : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ eC.hom ≫ α) := by
    rw [← Category.assoc, hInl, Category.assoc]
    exact hCartBase.precomp e.hom
  have hMem' : ∀ k : K _⦋0⦌, arrowVertexEquiv X
      ((simplicialRightConeDiagram.app K ≫ eC.hom ≫ α).app (op ⦋0⦌) k) ∈ S := fun k ↦ by
    rw [← Category.assoc, hInl, Category.assoc]
    exact hMemBase (e.hom.app (op ⦋0⦌) k)
  obtain ⟨hCartC, hApexC⟩ := hK (eC.hom ≫ α) h₀' h₁' hCart' hMem'
  refine ⟨fun a ↦ ?_, ?_⟩
  · have := hCartC (a ≫ eC.inv)
    rwa [Category.assoc, Iso.inv_hom_id_assoc] at this
  · have hV : eC.hom.app (op ⦋0⦌) (simplicialRightConeVertex K) = simplicialRightConeVertex L :=
      simplicialRightConeVertex_map e.hom
    simpa only [NatTrans.comp_app_apply, hV] using hApexC

/-- **Step 1:** Every initial simplicial set satisfies `DescendsAt`. -/
theorem descendsAt_of_isInitial {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hCoprod : IsStableUnderSmallCoproducts.{u, w} S)
    {K : SSet.{u}} (hK : Limits.IsInitial K) : DescendsAt S K := by
  let e : nerve (Discrete PEmpty.{u + 1}) ≅ K :=
    isInitialNerveDiscretePEmpty.uniqueUpToIso hK
  apply descendsAt_of_iso e
  intro α h₀ h₁ _ _
  have hApex : arrowVertexEquiv X (α.app (op ⦋0⦌) (simplicialRightConeVertex _)) ∈ S :=
    hCoprod PEmpty.{u + 1} α h₀ h₁ fun i ↦ PEmpty.elim i
  refine ⟨?_, hApex⟩
  apply isCartesianTransformation_rightCone_of_radial (isCartesianTransformation_of_discreteNerve _)
  intro k
  exact ((k.obj 0).as).elim

/-- **Step 2:** Every standard simplex `Δ[n]` satisfies `DescendsAt`. -/
theorem descendsAt_stdSimplex {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hPull : IsPullbackStableArrowClass S) (n : ℕ) :
    DescendsAt S (Δ[n] : SSet.{u}) := by
  let : FunctorToTypes.Small.{w} (Δ[n] : SSet.{u}) := small_of_finite _
  apply descendsAt_of_exists hColim hPull
  intro p hpCart hpMem
  let r : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ (Δ[n] : SSet.{u}) :=
    (simplicialJoinStdIso n 0).hom ≫ stdSimplex.map (SimplexCategory.σ (Fin.last n))
  have hrInl : simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ r = 𝟙 (Δ[n] : SSet.{u}) := by
    dsimp only [r]
    rw [← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp, ← stdSimplex.map_id]
    congr 1
    ext i
    dsimp [AugmentedSimplexCategory.inl', SimplexCategory.σ]
    exact congrArg Fin.val
      (Fin.predAbove_of_le_castSucc (Fin.last n) i.castSucc
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)))
  have hrInr : simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ r =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) := by
    dsimp only [r]
    rw [← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp]
    congr 1; ext i; fin_cases i
    change ((SimplexCategory.σ (Fin.last n)).toOrderHom
      ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom 0)).val = n
    rw [AugmentedSimplexCategory.inr'_eval]
    simp [SimplexCategory.σ, Fin.predAbove, Fin.lt_def]
  let : ((ihom (Δ[1] : SSet.{u})).obj X).Quasicategory := functorSimplicialSet_quasicategory Δ[1] X
  have hrColim : IsColimitDiagram (r ≫ p) := by
    let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))
    have htriv : trivialKanFibrations
        (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 _) (by simp)) :=
      trivialKanFibrations_simplicialUndercategoryRestrict v (isRightAnodyne_stdSimplex_lastVertex n) p
    let c : (simplicialUndercategory p) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv p).symm ⟨r ≫ p, by rw [← Category.assoc, hrInl, Category.id_comp]⟩
    suffices hInit : IsInfinityColimit p c by
      have := (isInfinityColimit_iff_isColimitDiagram p c).1 hInit
      simpa only [c, Equiv.apply_symm_apply] using this
    refine (isInitial_iff_of_trivialKanFibrations htriv c).2 ?_
    let cV := (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 _) (by simp)).app (op ⦋0⦌) c
    have hEqV : (simplicialUndercategoryVertexEquiv (v ≫ p) cV).val =
        SSet.const (SSet.yonedaEquiv (v ≫ p)) := by
      rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id, Equiv.apply_symm_apply,
        ← Category.assoc]
      have hConst : simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ r =
          stdSimplex.isTerminalObj₀.from _ ≫ v := by
        apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i
        fin_cases i
        · have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[0]) ≫ r = v := by
            have hl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInl Δ[0] Δ[0] := by
              apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
              rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
              exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
            rw [← Category.assoc, hl, ← Category.assoc, simplicialJoinInl_naturality,
              Category.assoc, hrInl, Category.comp_id]
          have h0' : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              stdSimplex.isTerminalObj₀.from _ ≫ v = v := by
            rw [← Category.assoc, ← Category.assoc,
              stdSimplex.isTerminalObj₀.hom_ext
                ((stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫
                  stdSimplex.isTerminalObj₀.from _)
                (𝟙 (Δ[0] : SSet.{u})), Category.id_comp]
          have h0_eq : stdSimplex.δ (1 : Fin 2) ≫
              (((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[0])) ≫ r) =
              stdSimplex.δ (1 : Fin 2) ≫
              (((simplicialJoinStdIso 0 0).inv ≫ stdSimplex.isTerminalObj₀.from _) ≫ v) := by
            simp only [Category.assoc]
            exact h0.trans h0'.symm
          have hEq := congrArg (fun f ↦ ((stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0).val)
            h0_eq
          have hEval : ∀ g : (Δ[1] : SSet.{u}) ⟶ Δ[n],
              (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g))).toOrderHom 0 =
                (stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom 0 := fun g ↦ by
            rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
          rw [hEval, hEval] at hEq
          exact hEq
        · have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[0]) ≫ r = v := by
            have hr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInr Δ[0] Δ[0] := by
              apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
              rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
              exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
            rw [← Category.assoc, hr, ← Category.assoc, simplicialJoinInr_naturality,
              Category.id_comp, hrInr]
          have h1' : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              stdSimplex.isTerminalObj₀.from _ ≫ v = v := by
            rw [← Category.assoc, ← Category.assoc,
              stdSimplex.isTerminalObj₀.hom_ext
                ((stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫
                  stdSimplex.isTerminalObj₀.from _)
                (𝟙 (Δ[0] : SSet.{u})), Category.id_comp]
          have h1_eq : stdSimplex.δ (0 : Fin 2) ≫
              (((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[0])) ≫ r) =
              stdSimplex.δ (0 : Fin 2) ≫
              (((simplicialJoinStdIso 0 0).inv ≫ stdSimplex.isTerminalObj₀.from _) ≫ v) := by
            simp only [Category.assoc]
            exact h1.trans h1'.symm
          have hEq := congrArg (fun f ↦ ((stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0).val)
            h1_eq
          have hEval : ∀ g : (Δ[1] : SSet.{u}) ⟶ Δ[n],
              (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g))).toOrderHom 0 =
                (stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom 1 := fun g ↦ by
            rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
          rw [hEval, hEval] at hEq
          exact hEq
      change (simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ r) ≫ p = _
      rw [hConst, Category.assoc]
      have hvp : v ≫ p = SSet.const (SSet.yonedaEquiv (v ≫ p)) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      conv_lhs => rw [hvp, SSet.comp_const]
    change IsInfinityColimit (v ≫ p) cV
    rw [isInfinityColimit_iff_isColimitDiagram, hEqV]
    let x := SSet.yonedaEquiv (v ≫ p)
    let e := simplicialUndercategoryIsoShared (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _)
    let c₀ := e.inv.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.pointUndercategoryIdentity x)
    have heq : e.hom.app (op ⦋0⦌) c₀ =
        LeanFormalizations.Quasicategories.pointUndercategoryIdentity x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
    have hc₀ : IsInfinityColimit (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) c₀ := by
      rw [isInfinityColimit_iff_isColimitCocone, heq]
      exact LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity x
    have hVal : (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) c₀).val =
        SSet.const x := by
      have hSh := simplicialUndercategoryHomEquiv_stdSimplex_right
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ⦋0⦌ (SSet.yonedaEquiv.symm c₀)
      rw [Equiv.apply_symm_apply] at hSh
      rw [simplicialUndercategoryVertexEquiv_apply_val, hSh,
        ← simplicialUndercategoryIsoShared_hom_app_right (SSet.const x) (op ⦋0⦌) c₀, heq]
      exact pointUndercategoryIdentity_right x
    exact (congrArg (fun f : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ _ ↦ IsColimitDiagram f) hVal).mp
      ((isInfinityColimit_iff_isColimitDiagram _ c₀).1 hc₀)
  refine ⟨r ≫ p, ?_, hrColim, hpCart.precomp r, ?_⟩
  · change simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ r ≫ p = p
    rw [← Category.assoc, hrInl, Category.id_comp]
  · have hApex : (r ≫ p).app (op ⦋0⦌) (simplicialRightConeVertex (Δ[n] : SSet.{u})) =
        p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
      have h1 := congrArg SSet.yonedaEquiv
        (show simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ r ≫ p =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ p by
          rw [← Category.assoc, hrInr])
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
      exact h1
    change arrowVertexEquiv X ((r ≫ p).app (op ⦋0⦌) (simplicialRightConeVertex (Δ[n] : SSet.{u}))) ∈ S
    rw [hApex]
    exact hpMem _

/-- **Step 3:** The pushout horn `Λ[2, 0]` satisfies `DescendsAt` under `IsStableUnderCartesianArrowPushouts`. -/
theorem descendsAt_horn20 {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hPush : IsStableUnderCartesianArrowPushouts S) :
    DescendsAt S (Λ[2, 0] : SSet.{u}) := by
  intro α h₀ h₁ hCartBase hMemBase
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    horn20RightConeIsoSquare.inv ≫ α
  have hσPush : IsPushoutSquare σ := by
    change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ horn20RightConeIsoSquare.inv ≫ α)
    rw [Iso.hom_inv_id_assoc]
    exact (isColimitDiagram_arrow_iff hColim α).2 ⟨h₀, h₁⟩
  have hNorth : IsCartesianEdge (arrowEndpoint X 1) (squareHorizontal 0 ≫ σ) := by
    rw [← horn20_base_edges.1, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hCartBase horn₂₀.ι₀₁
  have hWest : IsCartesianEdge (arrowEndpoint X 1) (squareVertical 0 ≫ σ) := by
    rw [← horn20_base_edges.2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hCartBase horn₂₀.ι₀₂
  have hVertexMem (k : (Λ[2, 0] : SSet.{u}) _⦋0⦌) (a b : Fin 2)
      (hk : (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) k =
        squareShapeVertex a b) :
      arrowVertexEquiv X (σ.app (op ⦋0⦌) (squareShapeVertex a b)) ∈ S := by
    have hEq : σ.app (op ⦋0⦌) (squareShapeVertex a b) =
        (simplicialRightConeDiagram.app _ ≫ α).app (op ⦋0⦌) k := by
      rw [← hk]
      change (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫
        horn20RightConeIsoSquare.inv ≫ α).app (op ⦋0⦌) k = _
      rw [Iso.hom_inv_id_assoc]; rfl
    rw [hEq]; exact hMemBase k
  have h00 : arrowVertexEquiv X (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ∈ S := by
    let v0 : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩
    refine hVertexMem v0 0 0 ?_
    have hinj := (mono_iff_injective (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1 inferInstance
    have h := congrArg (fun f ↦ f.app (op ⦋0⦌) v0) horn20RightConeIsoSquare_hom_inl.{u}
    exact hinj (h.trans (ComposableArrows.ext₀ rfl))
  have h10 : arrowVertexEquiv X (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∈ S := by
    let v1 : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩
    refine hVertexMem v1 1 0 ?_
    have hinj := (mono_iff_injective (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1 inferInstance
    have h := congrArg (fun f ↦ f.app (op ⦋0⦌) v1) horn20RightConeIsoSquare_hom_inl.{u}
    exact hinj (h.trans (ComposableArrows.ext₀ rfl))
  have h01 : arrowVertexEquiv X (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∈ S := by
    let v2 : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 2, by rw [horn_obj_zero]; trivial⟩
    refine hVertexMem v2 0 1 ?_
    have hinj := (mono_iff_injective (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1 inferInstance
    have h := congrArg (fun f ↦ f.app (op ⦋0⦌) v2) horn20RightConeIsoSquare_hom_inl.{u}
    exact hinj (h.trans (ComposableArrows.ext₀ rfl))
  obtain ⟨hSouth, hEast, h11⟩ := hPush σ hσPush hNorth hWest h00 h10 h01
  have hDiag : IsCartesianEdge (arrowEndpoint X 1)
      (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ σ) := by
    have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 = squareVertical 0 :=
      DisjointCoproductPullback.squareTriangle_first_zero
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 0 = squareHorizontal 1 :=
      DisjointCoproductPullback.squareTriangle_last_zero
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ squareTriangle.{u} 0 =
        lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl)
    have hFirst : IsCartesianEdge (arrowEndpoint X 1)
        (stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 ≫ σ) := by
      rw [← Category.assoc, hd2]; exact hWest
    have hLast : IsCartesianEdge (arrowEndpoint X 1)
        (stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 0 ≫ σ) := by
      rw [← Category.assoc, hd0]; exact hSouth
    simpa only [← Category.assoc, hd1] using
      (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint X 1)
        (squareTriangle.{u} 0 ≫ σ) hLast).1 hFirst
  have hCartSq : IsCartesianTransformation σ := by
    rw [isCartesianTransformation_iff_cartesianEdges]
    intro e
    rcases square_edge_cases e with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · rw [SSet.const_comp, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      exact isLimitDiagram_arrowCoherentSquare_of_isIso _
        (ColimitTransformation.isIso_homMk_const _ _ rfl)
    · exact hNorth
    · exact hSouth
    · exact hWest
    · exact hEast
    · exact hDiag
  refine ⟨?_, ?_⟩
  · have hEq : α = horn20RightConeIsoSquare.hom ≫ σ := by dsimp only [σ]; rw [Iso.hom_inv_id_assoc]
    rw [hEq]; exact hCartSq.precomp horn20RightConeIsoSquare.hom
  · have hEq : α.app (op ⦋0⦌) (simplicialRightConeVertex (Λ[2, 0] : SSet.{u})) =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      rw [← horn20RightConeIsoSquare_vertex]
      change α.app (op ⦋0⦌) _ =
        (horn20RightConeIsoSquare.hom ≫ horn20RightConeIsoSquare.inv ≫ α).app (op ⦋0⦌) _
      rw [Iso.hom_inv_id_assoc]
      rfl
    rwa [hEq]

end

end HigherToposTheory.LocalMorphismClasses
