module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedObjects
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# Fibrewise path objects and lifting against boundaries

Let `q : X ⟶ Z` be a Kan fibration onto a Kan complex. The fibrewise path object `P` of `q` is the
simplicial set of paths of `X` which are constant in `Z`. The endpoints of a path define a map
`d : P ⟶ X ×_Z X` through which the diagonal of `q` factors.

* `exists_fibrewisePathObject`: `d` is a Kan fibration, the evaluation `P ⟶ X` at an endpoint is a
  trivial fibration, and if `q` has the right lifting property against `∂Δ[k] ⟶ Δ[k]` for all
  `k ≤ m + 1`, then `d` has it for all `k ≤ m`. For the last statement one lifts against the
  inclusion of the boundary of the prism `Δ[k] × Δ[1]`, which has dimension `k + 1`.
* `KanFibrationReplacement.hasLiftingProperty_boundary`: if `g : X ⟶ Z` is bijective on simplices of
  dimension at most `m`, then every replacement of `g` by a Kan fibration has the right lifting
  property against `∂Δ[k] ⟶ Δ[k]` for `k ≤ m`.

We use both in `Chapter7/SpacesConnectiveTruncatedFactorization.lean` to recognize `m`-connective
maps of spaces: the lifting property for `k ≤ m` is a condition on the homotopy fibres, and the
first result is the induction step for the definition of connectivity through diagonals.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Lifting against monomorphisms of small dimension -/

/-- The lifting property against the boundary inclusions of dimension at most `m` implies the
lifting property against all monomorphisms with target of dimension at most `m`. -/
private theorem hasLiftingProperty_of_hasDimensionLE {X Y A B : SSet.{u}} {p : X ⟶ Y} {m : ℕ}
    (hp : ∀ k ≤ m, HasLiftingProperty (boundary.{u} k).ι p) (i : A ⟶ B) [Mono i]
    [B.HasDimensionLE m] : HasLiftingProperty i p := by
  let W : MorphismProperty SSet.{u} := (MorphismProperty.ofHoms fun _ : Unit ↦ p).llp
  have hW : W.rlp p := fun _ _ _ hj ↦ hj p ⟨()⟩
  refine MorphismProperty.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u} W ℕ i
    ⟨(relativeCellComplexOfMono i).transfiniteCompositionOfShape' fun s ↦ ?_⟩ p hW
  rintro _ _ _ ⟨⟩
  have hs : s.j < m + 1 := B.dim_lt_of_nonDegenerate ⟨_, (s.k : relativeCellComplexOfMono.Cell
    i s.j).nonDegenerate⟩ (m + 1)
  exact hp s.j (by omega)

/-! ### Lifting cylinders -/

/-- Lifting a cylinder `B × Δ[1]` which is given over `A × Δ[1]` and over `B × E`. -/
private theorem exists_cylinder_lift {A B E V W : SSet.{u}} (i : A ⟶ B) (j : E ⟶ Δ[1])
    (pp : (curriedTensor SSet.{u}).PushoutObjObj i j) (p : V ⟶ W) [HasLiftingProperty pp.ι p]
    (side : A ⊗ Δ[1] ⟶ V) (ends : B ⊗ E ⟶ V) (bottom : B ⊗ Δ[1] ⟶ W)
    (h : i ▷ E ≫ ends = A ◁ j ≫ side) (hside : side ≫ p = i ▷ Δ[1] ≫ bottom)
    (hends : ends ≫ p = B ◁ j ≫ bottom) :
    ∃ f : B ⊗ Δ[1] ⟶ V, i ▷ Δ[1] ≫ f = side ∧ B ◁ j ≫ f = ends ∧ f ≫ p = bottom := by
  have sq : CommSq (pp.isPushout.desc ends side h) pp.ι p bottom := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      exact hends
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      exact hside⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · change ((curriedTensor SSet.{u}).map i).app Δ[1] ≫ _ = side
    rw [← pp.inr_ι, Category.assoc, sq.fac_left, pp.isPushout.inr_desc]
  · change ((curriedTensor SSet.{u}).obj B).map j ≫ _ = ends
    rw [← pp.inl_ι, Category.assoc, sq.fac_left, pp.isPushout.inl_desc]

private theorem cancel_fst_point {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : fst X (Δ[0] : SSet.{u}) ≫ f = fst X (Δ[0] : SSet.{u}) ≫ g) : f = g := by
  let e : X ⟶ X ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
  have he : e ≫ fst X (Δ[0] : SSet.{u}) = 𝟙 X := CartesianMonoidalCategory.lift_fst _ _
  simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) h

/-- Lifting a homotopy along a Kan fibration, with a given start. -/
private theorem exists_homotopy_lift₀ {A B V W : SSet.{u}} (i : A ⟶ B) [Mono i] (p : V ⟶ W)
    [Fibration p] (side : A ⊗ Δ[1] ⟶ V) (l : B ⟶ V) (bottom : B ⊗ Δ[1] ⟶ W)
    (h : i ≫ l = SSet.ι₀ ≫ side) (hside : side ≫ p = i ▷ Δ[1] ≫ bottom)
    (hl : l ≫ p = SSet.ι₀ ≫ bottom) :
    ∃ f : B ⊗ Δ[1] ⟶ V, i ▷ Δ[1] ≫ f = side ∧ SSet.ι₀ ≫ f = l ∧ f ≫ p = bottom := by
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
    (stdSimplex.δ (1 : Fin 2))
  have : HasLiftingProperty pp.ι p := anodyneExtensions_pushoutObjObjι pp anodyneExtensions_δ_one p
    ((fibration_iff p).1 inferInstance)
  obtain ⟨f, h₁, h₂, h₃⟩ := exists_cylinder_lift i _ pp p side (fst _ _ ≫ l) bottom
    (by rw [whiskerLeft_δ_one_eq, CartesianMonoidalCategory.whiskerRight_fst_assoc, h,
      Category.assoc]) hside (by rw [whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, hl])
  refine ⟨f, h₁, cancel_fst_point ?_, h₃⟩
  rw [← h₂, whiskerLeft_δ_one_eq, Category.assoc]

/-- Lifting a homotopy along a Kan fibration, with a given end. -/
private theorem exists_homotopy_lift₁ {A B V W : SSet.{u}} (i : A ⟶ B) [Mono i] (p : V ⟶ W)
    [Fibration p] (side : A ⊗ Δ[1] ⟶ V) (r : B ⟶ V) (bottom : B ⊗ Δ[1] ⟶ W)
    (h : i ≫ r = SSet.ι₁ ≫ side) (hside : side ≫ p = i ▷ Δ[1] ≫ bottom)
    (hr : r ≫ p = SSet.ι₁ ≫ bottom) :
    ∃ f : B ⊗ Δ[1] ⟶ V, i ▷ Δ[1] ≫ f = side ∧ SSet.ι₁ ≫ f = r ∧ f ≫ p = bottom := by
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
    (stdSimplex.δ (0 : Fin 2))
  have : HasLiftingProperty pp.ι p := anodyneExtensions_pushoutObjObjι pp anodyneExtensions_δ_zero p
    ((fibration_iff p).1 inferInstance)
  obtain ⟨f, h₁, h₂, h₃⟩ := exists_cylinder_lift i _ pp p side (fst _ _ ≫ r) bottom
    (by rw [whiskerLeft_δ_zero_eq, CartesianMonoidalCategory.whiskerRight_fst_assoc, h,
      Category.assoc]) hside (by rw [whiskerLeft_δ_zero_eq, Category.assoc, Category.assoc, hr])
  refine ⟨f, h₁, cancel_fst_point ?_, h₃⟩
  rw [← h₂, whiskerLeft_δ_zero_eq, Category.assoc]

private theorem ι₀_comp_boundaryOneFamily {B V : SSet.{u}} (f : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ V)
    (g : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ V)
    (h : ∀ (v : Fin 2) (d : SimplexCategoryᵒᵖ) (b : B.obj d),
      f.app d (b, boundaryEndpointSimplex v) = g.app d (b, boundaryEndpointSimplex v)) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨b, z⟩
  rw [boundaryOne_is_endpoint z]
  exact h _ d b

/-- Lifting a homotopy with given start and end. -/
private theorem exists_homotopy_lift {A B V W : SSet.{u}} (i : A ⟶ B)
    (pp : (curriedTensor SSet.{u}).PushoutObjObj i (boundary.{u} 1).ι) (p : V ⟶ W)
    [HasLiftingProperty pp.ι p] (side : A ⊗ Δ[1] ⟶ V) (l r : B ⟶ V) (bottom : B ⊗ Δ[1] ⟶ W)
    (h₀ : i ≫ l = SSet.ι₀ ≫ side) (h₁ : i ≫ r = SSet.ι₁ ≫ side)
    (hside : side ≫ p = i ▷ Δ[1] ≫ bottom) (hl : l ≫ p = SSet.ι₀ ≫ bottom)
    (hr : r ≫ p = SSet.ι₁ ≫ bottom) :
    ∃ f : B ⊗ Δ[1] ⟶ V, i ▷ Δ[1] ≫ f = side ∧ SSet.ι₀ ≫ f = l ∧ SSet.ι₁ ≫ f = r ∧
      f ≫ p = bottom := by
  obtain ⟨f, hf₁, hf₂, hf₃⟩ := exists_cylinder_lift i _ pp p side (boundaryOneFamily l r) bottom
    (ι₀_comp_boundaryOneFamily _ _ fun v d a ↦ by
      refine (boundaryOneFamily_app_endpoint l r v (i.app d a)).trans ?_
      fin_cases v
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) a
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) a) hside
    (ι₀_comp_boundaryOneFamily _ _ fun v d b ↦ by
      refine (congrArg (p.app d) (boundaryOneFamily_app_endpoint l r v b)).trans ?_
      fin_cases v
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl d) b
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr d) b)
  refine ⟨f, hf₁, ?_, ?_, hf₃⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro b
    exact (congrArg (fun c : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ V ↦
      c.app d (b, boundaryEndpointSimplex 0)) hf₂).trans (boundaryOneFamily_app_endpoint l r 0 b)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro b
    exact (congrArg (fun c : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ V ↦
      c.app d (b, boundaryEndpointSimplex 1)) hf₂).trans (boundaryOneFamily_app_endpoint l r 1 b)

/-! ### The fibrewise path object -/

variable {X Z : SSet.{u}}

/-- The simplicial set of paths in `X` which are constant in `Z`. -/
private theorem exists_pathObject (q : X ⟶ Z) [Fibration q] [Z.KanComplex] :
    ∃ (P : SSet.{u}) (e : P ⊗ Δ[1] ⟶ X) (z : P ⟶ Z), P.KanComplex ∧ e ≫ q = fst _ _ ≫ z ∧
      (∀ (B : SSet.{u}) (H : B ⊗ Δ[1] ⟶ X) (b : B ⟶ Z), H ≫ q = fst _ _ ≫ b →
        ∃ φ : B ⟶ P, φ ▷ Δ[1] ≫ e = H ∧ φ ≫ z = b) ∧
      ∀ (B : SSet.{u}) (φ ψ : B ⟶ P), φ ▷ Δ[1] ≫ e = ψ ▷ Δ[1] ≫ e → φ ≫ z = ψ ≫ z → φ = ψ := by
  let c : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj Z := curry (snd _ _)
  let P := pullback ((ihom (Δ[1] : SSet.{u})).map q) c
  let π₁ : P ⟶ (ihom (Δ[1] : SSet.{u})).obj X := pullback.fst _ _
  let z : P ⟶ Z := pullback.snd _ _
  have hπ : π₁ ≫ (ihom (Δ[1] : SSet.{u})).map q = z ≫ c := pullback.condition
  let e : P ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ uncurry π₁
  have he {B : SSet.{u}} (φ : B ⟶ P) : φ ▷ Δ[1] ≫ e = (β_ _ _).hom ≫ uncurry (φ ≫ π₁) := by
    rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    rfl
  have : Fibration z := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp).of_isPullback (IsPullback.of_hasPullback _ c)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  refine ⟨P, e, z, isFibrant_of_fibration z, ?_, fun B H b h ↦ ?_, fun B φ ψ h h' ↦ ?_⟩
  · rw [Category.assoc, ← uncurry_natural_right, hπ, uncurry_natural_left, uncurry_curry]
    rfl
  · have h' : curry ((β_ _ _).hom ≫ H) ≫ (ihom (Δ[1] : SSet.{u})).map q = b ≫ c := by
      rw [← curry_natural_right, ← curry_natural_left, Category.assoc, h]
      rfl
    refine ⟨pullback.lift _ _ h', ?_, pullback.lift_snd _ _ _⟩
    rw [he, pullback.lift_fst, uncurry_curry]
    rfl
  · refine pullback.hom_ext ?_ h'
    rw [he, he] at h
    exact uncurry_injective ((cancel_epi (β_ B (Δ[1] : SSet.{u})).hom).1 h)

/-- **Fibrewise path objects.** Let `q : X ⟶ Z` be a Kan fibration onto a Kan complex. The diagonal
`X ⟶ X ×_Z X` factors through a Kan complex `P` as `s ≫ d`, where `d` is a Kan fibration and
`d ≫ pr₁ : P ⟶ X` is a trivial fibration. If `q` has the right lifting property against
`∂Δ[k] ⟶ Δ[k]` for all `k ≤ m + 1`, then `d` has it for all `k ≤ m`. -/
theorem exists_fibrewisePathObject (q : X ⟶ Z) [Fibration q] [Z.KanComplex] :
    ∃ (P : SSet.{u}) (d : P ⟶ pullback q q) (s : X ⟶ P), P.KanComplex ∧ Fibration d ∧
      s ≫ d = pullback.lift (𝟙 X) (𝟙 X) rfl ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp (d ≫ pullback.fst q q) ∧
          ∀ m : ℕ, (∀ k ≤ m + 1, HasLiftingProperty (boundary.{u} k).ι q) →
            ∀ k ≤ m, HasLiftingProperty (boundary.{u} k).ι d := by
  obtain ⟨P, e, z, hP, hez, hex, hext⟩ := exists_pathObject q
  have hd : (SSet.ι₀ ≫ e) ≫ q = (SSet.ι₁ ≫ e) ≫ q := by
    rw [Category.assoc, Category.assoc, hez, SSet.ι₀_fst_assoc, SSet.ι₁_fst_assoc]
  let d : P ⟶ pullback q q := pullback.lift (SSet.ι₀ ≫ e) (SSet.ι₁ ≫ e) hd
  have hd₀ : d ≫ pullback.fst q q = SSet.ι₀ ≫ e := pullback.lift_fst _ _ _
  have hd₁ : d ≫ pullback.snd q q = SSet.ι₁ ≫ e := pullback.lift_snd _ _ _
  have hdz : d ≫ pullback.fst q q ≫ q = z := by
    rw [← Category.assoc, hd₀, Category.assoc, hez, SSet.ι₀_fst_assoc]
  -- Lifting along `d` is lifting of homotopies with given endpoints along `q`.
  have key {A B : SSet.{u}} (i : A ⟶ B)
      (h : HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
        (boundary.{u} 1).ι).ι q) : HasLiftingProperty i d := by
    refine ⟨fun {a b} sq ↦ ?_⟩
    have w := sq.w
    obtain ⟨f, hf₁, hf₂, hf₃, hf₄⟩ := exists_homotopy_lift i
      (Functor.PushoutObjObj.ofHasPushout _ _ _) q (a ▷ Δ[1] ≫ e)
      (b ≫ pullback.fst q q) (b ≫ pullback.snd q q) (fst _ _ ≫ b ≫ pullback.fst q q ≫ q)
      (by rw [← Category.assoc, ← w, Category.assoc, hd₀, SSet.ι₀_comp_assoc])
      (by rw [← Category.assoc, ← w, Category.assoc, hd₁, SSet.ι₁_comp_assoc])
      (by rw [Category.assoc, hez, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc i, ← w, Category.assoc,
        hdz])
      (by rw [SSet.ι₀_fst_assoc, Category.assoc])
      (by rw [SSet.ι₁_fst_assoc, Category.assoc, pullback.condition])
    obtain ⟨φ, hφ, hφz⟩ := hex B f _ hf₄
    refine ⟨⟨φ, hext _ _ _ ?_ ?_, pullback.hom_ext ?_ ?_⟩⟩
    · rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hφ, hf₁]
    · rw [Category.assoc, hφz, ← Category.assoc i, ← w, Category.assoc, hdz]
    · rw [Category.assoc, hd₀, ← SSet.ι₀_comp_assoc, hφ, hf₂]
    · rw [Category.assoc, hd₁, ← SSet.ι₁_comp_assoc, hφ, hf₃]
  obtain ⟨s, hs, hsz⟩ := hex X (fst _ _) q rfl
  refine ⟨P, d, s, hP, ?_, pullback.hom_ext ?_ ?_, fun A B i hi ↦ ?_, fun m h k hk ↦ key _ ?_⟩
  · rw [fibration_iff]
    intro A B i hi
    exact key i (anodyneExtensions_pushoutObjObjι' _ (fun _ _ p hp ↦ hp i hi) q
      ((fibration_iff q).1 inferInstance))
  · rw [Category.assoc, hd₀, ← SSet.ι₀_comp_assoc, hs, pullback.lift_fst]
    rfl
  · rw [Category.assoc, hd₁, ← SSet.ι₁_comp_assoc, hs, pullback.lift_snd]
    rfl
  · have : Mono i := hi
    rw [hd₀]
    refine ⟨fun {a b} sq ↦ ?_⟩
    have w := sq.w
    obtain ⟨f, hf₁, hf₂, hf₃⟩ := exists_homotopy_lift₀ i q (a ▷ Δ[1] ≫ e) b (fst _ _ ≫ b ≫ q)
      (by rw [← w, SSet.ι₀_comp_assoc])
      (by rw [Category.assoc, hez, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc i, ← w, Category.assoc,
        Category.assoc, hez, SSet.ι₀_fst_assoc])
      (by rw [SSet.ι₀_fst_assoc])
    obtain ⟨φ, hφ, hφz⟩ := hex B f _ hf₃
    refine ⟨⟨φ, hext _ _ _ ?_ ?_, ?_⟩⟩
    · rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hφ, hf₁]
    · rw [Category.assoc, hφz, ← Category.assoc i, ← w, Category.assoc, Category.assoc, hez,
        SSet.ι₀_fst_assoc]
    · rw [← SSet.ι₀_comp_assoc, hφ, hf₂]
  · have : Mono (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (boundary.{u} k).ι
      (boundary.{u} 1).ι).ι := mono_pushoutProduct _
    have : (((curriedTensor SSet.{u}).obj Δ[k]).obj Δ[1]).HasDimensionLE (m + 1) :=
      hasDimensionLE_prod (X₁ := Δ[k]) (X₂ := Δ[1]) k 1 (m + 1) (by omega)
    exact hasLiftingProperty_of_hasDimensionLE h _

/-! ### Maps which are bijective in low dimensions -/

/-- Let `g : X ⟶ Z` be a map of Kan complexes which is bijective on simplices of dimension at most
`m`. Then every replacement of `g` by a Kan fibration has the right lifting property against
`∂Δ[k] ⟶ Δ[k]` for all `k ≤ m`. -/
theorem KanFibrationReplacement.hasLiftingProperty_boundary [Z.KanComplex] {g : X ⟶ Z}
    (R : KanFibrationReplacement g) {m : ℕ}
    (hg : ∀ k ≤ m, Function.Bijective (g.app (op ⦋k⦌))) {k : ℕ} (hk : k ≤ m) :
    HasLiftingProperty (boundary.{u} k).ι R.p := by
  have hb (j : ℕ) (hj : j ≤ m) :
      Function.Bijective fun x : (Δ[j] : SSet.{u}) ⟶ X ↦ x ≫ g := by
    have h : (fun x : (Δ[j] : SSet.{u}) ⟶ X ↦ x ≫ g) =
        SSet.yonedaEquiv.symm ∘ g.app (op ⦋j⦌) ∘ SSet.yonedaEquiv := by
      funext x
      apply SSet.yonedaEquiv.injective
      simp [SSet.yonedaEquiv_comp]
    rw [h]
    exact SSet.yonedaEquiv.symm.bijective.comp ((hg j hj).comp SSet.yonedaEquiv.bijective)
  have hinj {φ ψ : (∂Δ[k] : SSet.{u}) ⟶ X} (h : φ ≫ g = ψ ≫ g) : φ = ψ := by
    obtain _ | k := k
    · exact boundary.hom_ext₀
    · refine boundary.hom_ext fun j ↦ (hb k (by omega)).1 ?_
      simp only [Category.assoc, h]
  obtain ⟨r, -, ⟨H⟩⟩ := R.hasSimplicialHomotopyInverse
  refine ⟨fun {a b} sq ↦ ?_⟩
  have w := sq.w
  let i := (boundary.{u} k).ι
  have hH₀ : SSet.ι₀ ≫ H.h = r ≫ R.i := H.h₀
  have hH₁ : SSet.ι₁ ≫ H.h = 𝟙 _ := H.h₁
  let t : Z ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Z
  have : Fibration t := by
    let T := stdSimplex.isTerminalObj₀.{u}
    exact (isFibrant_iff_of_isTerminal t T).1 inferInstance
  -- Extend the homotopy from `r ≫ R.i` to the identity to a homotopy of `b`.
  obtain ⟨K, hK₁, hK₂, -⟩ := exists_homotopy_lift₁ i t (a ▷ Δ[1] ≫ H.h ≫ R.p) b
    (stdSimplex.isTerminalObj₀.from _)
    (by rw [SSet.ι₁_comp_assoc, reassoc_of% hH₁, w]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- The other end of the homotopy lifts to `X`.
  obtain ⟨x, hx⟩ := (hb k hk).2 (SSet.ι₀ ≫ K)
  dsimp only at hx
  have hix : i ≫ x = a ≫ r := hinj (by
    rw [Category.assoc, hx, ← SSet.ι₀_comp_assoc, hK₁, SSet.ι₀_comp_assoc, reassoc_of% hH₀, R.fac,
      Category.assoc])
  obtain ⟨f, hf₁, -, hf₃⟩ := exists_homotopy_lift₀ i R.p (a ▷ Δ[1] ≫ H.h) (x ≫ R.i) K
    (by rw [← Category.assoc, hix, SSet.ι₀_comp_assoc, hH₀, Category.assoc])
    (by rw [hK₁, Category.assoc]) (by rw [Category.assoc, R.fac, hx])
  refine ⟨⟨SSet.ι₁ ≫ f, ?_, ?_⟩⟩
  · rw [← SSet.ι₁_comp_assoc]
    change SSet.ι₁ ≫ i ▷ Δ[1] ≫ f = a
    rw [hf₁, SSet.ι₁_comp_assoc, hH₁, Category.comp_id]
  · rw [Category.assoc, hf₃, hK₂]

end

end HigherToposTheory
