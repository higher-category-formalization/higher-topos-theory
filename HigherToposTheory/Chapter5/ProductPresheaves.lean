module

public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Presheaves on a disjoint union

Presheaves of spaces on the disjoint union of a small family of small simplicial sets form the
product of the presheaves on the summands: `P(⊔ Cᵢ) ≅ ∏ P(Cᵢ)`, an isomorphism of simplicial sets.
The index type may live in a larger universe as long as it is small, and the disjoint union then
stays in the universe of the family. A disjoint union of quasicategories is a quasicategory, since
horns are connected.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

section Sigma

variable {ι : Type w} [Small.{u} ι] (C : ι → SSet.{u})

/-- The action of a simplicial operator on the simplices of the summands. -/
private def sigmaMap {d d' : SimplexCategoryᵒᵖ} (a : d ⟶ d') (x : Σ i, (C i).obj d) :
    Σ i, (C i).obj d' :=
  ⟨x.1, (C x.1).map a x.2⟩

/-- The disjoint union of a small family of simplicial sets. -/
def smallSigma : SSet.{u} where
  obj d := Shrink.{u} (Σ i, (C i).obj d)
  map a := ↾fun x ↦ equivShrink _ (sigmaMap C a ((equivShrink _).symm x))
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro x
    refine (congrArg (equivShrink _) (?_ : _ = (equivShrink _).symm x)).trans
      (Equiv.apply_symm_apply _ x)
    exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((C _).map_id d) _))
  map_comp {d d' d''} a b := by
    apply ConcreteCategory.hom_ext
    intro x
    refine congrArg (equivShrink _) (Eq.trans ?_
      (congrArg (sigmaMap C b) (Equiv.symm_apply_apply (equivShrink _) _).symm))
    exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((C _).map_comp a b) _))

/-- The inclusion of a summand. -/
def smallSigmaι (i : ι) : C i ⟶ smallSigma C where
  app d := ↾fun x ↦ equivShrink (Σ i, (C i).obj d) ⟨i, x⟩
  naturality d d' a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun p ↦ equivShrink (Σ i, (C i).obj d') (sigmaMap C a p))
      (Equiv.symm_apply_apply (equivShrink (Σ i, (C i).obj d)) ⟨i, x⟩).symm

/-- Every simplex of the disjoint union lies in exactly one summand. -/
theorem bijective_smallSigmaι (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x : Σ i, (C i).obj d ↦ (smallSigmaι C x.1).app d x.2 :=
  (equivShrink (Σ i, (C i).obj d)).bijective

/-- The index of the summand which contains a simplex. -/
private def smallSigmaIndex {d : SimplexCategoryᵒᵖ} (x : (smallSigma C).obj d) : ι :=
  ((equivShrink (Σ i, (C i).obj d)).symm x).1

private theorem smallSigmaIndex_map {d d' : SimplexCategoryᵒᵖ} (a : d ⟶ d')
    (x : (smallSigma C).obj d) :
    smallSigmaIndex C ((smallSigma C).map a x) = smallSigmaIndex C x :=
  congrArg Sigma.fst (Equiv.symm_apply_apply (equivShrink (Σ i, (C i).obj d')) _)

private theorem smallSigmaIndex_ι {d : SimplexCategoryᵒᵖ} {i : ι} (x : (C i).obj d) :
    smallSigmaIndex C ((smallSigmaι C i).app d x) = i :=
  congrArg Sigma.fst (Equiv.symm_apply_apply (equivShrink (Σ i, (C i).obj d)) _)

/-- The index of the summand, as a map to a discrete category. -/
private def smallSigmaToDiscrete : smallSigma C ⟶ nerve (Discrete (Shrink.{u} ι)) where
  app d := ↾fun x ↦ (Functor.const _).obj ⟨equivShrink ι (smallSigmaIndex C x)⟩
  naturality d d' a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun k : ι ↦ ((Functor.const (Fin (d'.unop.len + 1))).obj
      (Discrete.mk (equivShrink.{u} ι k)))) (smallSigmaIndex_map C a x)

/-- **A disjoint union of quasicategories is a quasicategory.** -/
theorem quasicategory_smallSigma (h : ∀ i, (C i).Quasicategory) :
    (smallSigma C).Quasicategory where
  hornFilling' n k f h₀ hₙ := by
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h₀ hₙ (f ≫ smallSigmaToDiscrete C)
    let G := SSet.yonedaEquiv g
    -- The horn lies in one summand, since the discrete simplex `G` is constant.
    let i : ι := (equivShrink ι).symm (G.obj 0).as
    have hf (d : SimplexCategoryᵒᵖ) (x : (Λ[n + 2, k] : SSet.{u}).obj d) :
        smallSigmaIndex C (f.app d x) = i := by
      have h₁ : (smallSigmaToDiscrete C).app d (f.app d x) = g.app d (Λ[n + 2, k].ι.app d x) :=
        ConcreteCategory.congr_hom (congr_app hg d) x
      let y := Λ[n + 2, k].ι.app d x
      have h₂ : g.app d y = (nerve (Discrete (Shrink.{u} ι))).map (stdSimplex.objEquiv y).op G := by
        conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
        exact SSet.yonedaEquiv_symm_app G y
      have h₃ := congrArg (fun F : ComposableArrows (Discrete (Shrink.{u} ι)) d.unop.len ↦
        (F.obj 0).as) (h₁.trans h₂)
      have h₄ (j : Fin (n + 3)) : (G.obj j).as = (G.obj 0).as :=
        (Discrete.eq_of_hom (G.map (homOfLE (Fin.zero_le j)))).symm
      exact (Equiv.eq_symm_apply _).2 (h₃.trans (h₄ _))
    have hinj (d : SimplexCategoryᵒᵖ) :
        Function.Injective fun c : (C i).obj d ↦ (smallSigmaι C i).app d c := fun a b hab ↦ by
      have := (bijective_smallSigmaι C d).1 (a₁ := ⟨i, a⟩) (a₂ := ⟨i, b⟩) hab
      exact eq_of_heq (Sigma.mk.inj this).2
    have hc (d : SimplexCategoryᵒᵖ) (x : (Λ[n + 2, k] : SSet.{u}).obj d) :
        ∃ c : (C i).obj d, (smallSigmaι C i).app d c = f.app d x := by
      obtain ⟨⟨j, c⟩, hj⟩ := (bijective_smallSigmaι C d).2 (f.app d x)
      have : j = i := by
        rw [← hf d x, ← hj]
        exact (smallSigmaIndex_ι C c).symm
      subst this
      exact ⟨c, hj⟩
    choose c hc using hc
    let f' : (Λ[n + 2, k] : SSet.{u}) ⟶ C i :=
      { app d := ↾(c d)
        naturality d d' a := by
          apply ConcreteCategory.hom_ext
          intro x
          apply hinj d'
          refine (hc d' _).trans ?_
          refine (ConcreteCategory.congr_hom (f.naturality a) x).trans ?_
          refine (congrArg ((smallSigma C).map a) (hc d x).symm).trans ?_
          exact (ConcreteCategory.congr_hom ((smallSigmaι C i).naturality a) (c d x)).symm }
    have hf' : f' ≫ smallSigmaι C i = f := by
      ext d x
      exact hc d x
    have := h i
    obtain ⟨s, hs⟩ := SSet.Quasicategory.hornFilling h₀ hₙ f'
    exact ⟨s ≫ smallSigmaι C i, by rw [← Category.assoc, ← hs, hf']⟩

end Sigma

section InternalHom

variable {ι : Type v} {K : SSet.{v}} {K' : ι → SSet.{v}} (k : ∀ i, K' i ⟶ K)

/-- A map out of a disjoint union times `Z` is a family of maps out of the summands times `Z`. -/
private theorem exists_glue (hk : ∀ d, Function.Bijective
    fun x : Σ i, (K' i).obj d ↦ (k x.1).app d x.2) {Z T : SSet.{v}} (h : ∀ i, K' i ⊗ Z ⟶ T) :
    ∃ g : K ⊗ Z ⟶ T, ∀ i, k i ▷ Z ≫ g = h i := by
  let e (d : SimplexCategoryᵒᵖ) := Equiv.ofBijective _ (hk d)
  have he (d d' : SimplexCategoryᵒᵖ) (a : d ⟶ d') (x : K.obj d) :
      (e d').symm (K.map a x) = ⟨((e d).symm x).1, (K' _).map a ((e d).symm x).2⟩ := by
    rw [Equiv.symm_apply_eq]
    obtain ⟨x, rfl⟩ := (e d).surjective x
    rw [Equiv.symm_apply_apply]
    exact (ConcreteCategory.congr_hom ((k x.1).naturality a) x.2).symm
  refine ⟨{ app d := ↾fun x ↦ (h ((e d).symm x.1).1).app d (((e d).symm x.1).2, x.2)
            naturality d d' a := ?_ }, fun i ↦ ?_⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨x, z⟩
    let F (p : Σ i, (K' i).obj d') : T.obj d' := (h p.1).app d' (p.2, Z.map a z)
    refine (congrArg F (he d d' a x)).trans ?_
    exact ConcreteCategory.congr_hom ((h ((e d).symm x).1).naturality a)
      ((((e d).symm x).2, z) : (K' ((e d).symm x).1).obj d × Z.obj d)
  · ext d ⟨x, z⟩
    let F (p : Σ i, (K' i).obj d) : T.obj d := (h p.1).app d (p.2, z)
    exact congrArg F ((e d).symm_apply_apply ⟨i, x⟩)

/-- **Diagrams on a disjoint union form a product.** The hypothesis says that `K` is the disjoint
union of the `K' i`. -/
theorem isIso_piLift_pre_of_bijective (hk : ∀ d, Function.Bijective
    fun x : Σ i, (K' i).obj d ↦ (k x.1).app d x.2) (T : SSet.{v}) :
    IsIso (Pi.lift fun i ↦ (pre (k i)).app T :
      (ihom K).obj T ⟶ ∏ᶜ fun i ↦ (ihom (K' i)).obj T) := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  have hu (x : Z ⟶ (ihom K).obj T) (i : ι) :
      uncurry ((x ≫ Pi.lift fun i ↦ (pre (k i)).app T) ≫
        Pi.π (fun i ↦ (ihom (K' i)).obj T) i) = k i ▷ Z ≫ uncurry x := by
    rw [Category.assoc, Pi.lift_comp_π, uncurry_pre_app]
  constructor
  · intro x y hxy
    apply uncurry_injective
    ext d ⟨a, z⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := (hk d).2 a
    have h := (hu x i).symm.trans ((congrArg (fun f ↦ uncurry (f ≫
      Pi.π (fun i ↦ (ihom (K' i)).obj T) i)) hxy).trans (hu y i))
    exact ConcreteCategory.congr_hom (congr_app h d) ((a, z) : (K' i).obj d × Z.obj d)
  · intro x
    obtain ⟨g, hg⟩ := exists_glue k hk fun i ↦ uncurry (x ≫ Pi.π _ i)
    refine ⟨curry g, ?_⟩
    apply Pi.hom_ext
    intro i
    apply uncurry_injective
    rw [hu, uncurry_curry, hg]

end InternalHom

section Presheaves

variable {ι : Type (u + 1)} [Small.{u} ι] (C : ι → SSet.{u})

/-- **Presheaves on a disjoint union.** The components are the restrictions to the summands. -/
def presheavesSmallSigmaIso :
    printedPresheaves (smallSigma C) ≅ ∏ᶜ fun i ↦ printedPresheaves (C i) :=
  have := isIso_piLift_pre_of_bijective
    (fun i ↦ (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (smallSigmaι C i))) (fun d ↦ by
      constructor
      · rintro ⟨i, a⟩ ⟨j, b⟩ hab
        have := (bijective_smallSigmaι C _).1 (a₁ := ⟨i, SSet.opObjEquiv a.down⟩)
          (a₂ := ⟨j, SSet.opObjEquiv b.down⟩) (congrArg (fun z ↦ SSet.opObjEquiv z.down) hab)
        obtain rfl : i = j := congrArg Sigma.fst this
        exact Sigma.ext rfl (heq_of_eq (ULift.down_injective
          (SSet.opObjEquiv.injective (eq_of_heq (Sigma.mk.inj this).2))))
      · intro x
        obtain ⟨⟨i, c⟩, hc⟩ := (bijective_smallSigmaι C _).2 (SSet.opObjEquiv x.down)
        exact ⟨⟨i, ULift.up (SSet.opObjEquiv.symm c)⟩, ULift.down_injective
          (SSet.opObjEquiv.injective hc)⟩) spaces.{u}
  asIso (Pi.lift fun i ↦ (pre ((SSet.uliftFunctor.{u + 1, u}).map
    (SSet.opFunctor.map (smallSigmaι C i)))).app spaces.{u})

/-- The component at `i` is the restriction to the summand `C i`. -/
@[reassoc]
theorem presheavesSmallSigmaIso_hom_π (i : ι) :
    (presheavesSmallSigmaIso C).hom ≫ Pi.π (fun i ↦ printedPresheaves (C i)) i =
      (pre ((SSet.uliftFunctor.{u + 1, u}).map
        (SSet.opFunctor.map (smallSigmaι C i)))).app spaces.{u} :=
  Pi.lift_comp_π _ _

end Presheaves

end

end HigherToposTheory
