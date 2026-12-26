module

public import HigherToposTheory.Chapter7.WielandOrbitCharts
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter6.ConnectivityUniverseLift
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Space-valued limit decomposition over canonical Wieland orbit charts

For the finite-site comparison of
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 2017, pp. 736–737), the opposite probe index `(restrictedOver R)ᵒᵖ` splits
over the canonical orbit charts of `X : FiniteSite p` as a disjoint union of the
opposite standard sieve slices `(WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ`.

1. **Nerve of a disjoint union.** For any small family of small categories `J : A → Type u`,
   the canonical map `∐ a, nerve (J a) ⟶ nerve (Σ a, J a)` is an isomorphism of simplicial
   sets (`nerveSigmaIso`), and similarly after universe lift (`liftedNerveSigmaIso`).
2. **Cone-level dual of HTT Proposition 4.4.1.1.** Dualizing
   `CoproductColimits.isInfinityColimit_coproductColimitSpan_iff` yields the cone-level
   span equivalence `isLimitDiagram_coproductLimitSpan_iff` in any quasicategory `C`:
   given branch limit cones `pBar α` and any cone `qBar` over `∐ α, Δ⁰ ⋆ K α`, its
   restriction to `∐ K` is a limit diagram iff its restriction to the discrete cone points
   is a product diagram.
3. **Restricted-sieve descent on `FiniteSite p`.** For any quasicategory `C : SSet.{1}`
   (in particular `spaces.{0}`) and any cone `q` over `(restrictedOver ⊤)ᵒᵖ`:
   - Unconditionally, `IsLimitDiagram q ↔ IsProductDiagram (orbitChartProductCone p X q)`.
   - When `q` has base `F ∘ proj` and each branch cone `orbitBranchCone p R c F` is a
     limit diagram, `IsLimitDiagram (restrictedSieveSubcone p R q) ↔ IsLimitDiagram q`.
   - For the actual loop-space diagram of HTT Warning 7.2.2.31 and any covering sieve
     `R ∈ finiteTopology p X`, `wielandLoopSieveCone_isLimit` discharges the branch
     limit hypothesis unconditionally.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (simplicialJoinOpIso simplicialJoinOpIso_inl simplicialJoinOpIso_inr
   simplicialJoinOpIso_naturality
   uliftStdIso uliftJoinIso uliftJoinIso_inl uliftJoinIso_inr)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem joinMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : SSet.{u}}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) :
    simplicialJoinBifunctor.map (f₁ ×ₘ g₁) ≫ simplicialJoinBifunctor.map (f₂ ×ₘ g₂) =
      simplicialJoinBifunctor.map ((f₁ ≫ f₂) ×ₘ (g₁ ≫ g₂)) :=
  (simplicialJoinBifunctor.map_comp (f₁ ×ₘ g₁) (f₂ ×ₘ g₂)).symm

private theorem sigma_ι_map_assoc {A : Type u} {F G : A → SSet.{u}} {Z : SSet.{u}}
    (f : ∀ a, F a ⟶ G a) (a : A) (h : (∐ G) ⟶ Z) :
    Limits.Sigma.ι F a ≫ Limits.Sigma.map f ≫ h = f a ≫ Limits.Sigma.ι G a ≫ h :=
  Limits.Sigma.ι_map_assoc f a h

/-! ### Nerve of a categorical disjoint union and universe-lifted coproducts -/

section NerveSigma

variable {A : Type u} (J : A → Type u) [∀ a, SmallCategory (J a)]

/-- The canonical comparison from the coproduct of nerves to the nerve of the disjoint union
category `Σ a, J a`. -/
def nerveSigmaHom : (∐ fun a : A ↦ nerve (J a)) ⟶ nerve (Σ a : A, J a) :=
  Limits.Sigma.desc fun a ↦ nerveMap (CategoryTheory.Sigma.incl a)

private theorem sigma_incl_comp_inj {B : Type u} {F : B → Type u} [∀ b, SmallCategory (F b)]
    {a : B} {n : ℕ} {x y : Fin (n + 1) ⥤ F a}
    (h : x ⋙ CategoryTheory.Sigma.incl a = y ⋙ CategoryTheory.Sigma.incl a) : x = y := by
  have hobj : ∀ i, x.obj i = y.obj i := fun i ↦
    eq_of_heq (Sigma.mk.inj_iff.mp (CategoryTheory.Functor.congr_obj h i)).2
  refine CategoryTheory.Functor.ext hobj (fun i j f ↦ ?_)
  apply CategoryTheory.Sigma.SigmaHom.mk.inj
  change (x ⋙ CategoryTheory.Sigma.incl a).map f =
    (CategoryTheory.Sigma.incl a).map (eqToHom (hobj i) ≫ y.map f ≫ eqToHom (hobj j).symm)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h f

private theorem sigmaHom_fst_eq {B : Type u} {F : B → Type u} [∀ b, SmallCategory (F b)]
    {u v : Σ b : B, F b} (f : CategoryTheory.Sigma.SigmaHom u v) : v.1 = u.1 := by
  cases f
  rfl

private theorem eval_coproductIso_apply {B : Type u} (K : B → SSet.{u})
    (d : SimplexCategoryᵒᵖ) (b : B) (x : (K b).obj d) :
    ((PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) K ≪≫
        Types.coproductIso.{u, u} (fun a ↦ (K a).obj d)).hom)
      ((Limits.Sigma.ι K b).app d x) = ⟨b, x⟩ := by
  let F := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  have h : F.map (Limits.Sigma.ι K b) ≫ (PreservesCoproduct.iso F K).hom =
      Limits.Sigma.ι (fun a ↦ F.obj (K a)) b := by
    rw [← cancel_mono (PreservesCoproduct.iso F K).inv, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom]
    exact (Limits.ι_comp_sigmaComparison F K b).symm
  change ((F.map (Limits.Sigma.ι K b) ≫ (PreservesCoproduct.iso F K).hom ≫
    (Types.coproductIso.{u, u} _).hom) x) = _
  rw [← Category.assoc, h, Types.coproductIso_ι_comp_hom]
  rfl

private theorem nerveSigmaHom_app_bijective (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveSigmaHom J).app d) := by
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let e : (∐ fun a : A ↦ nerve (J a)).obj d ≃ Σ a : A, (nerve (J a)).obj d :=
    (PreservesCoproduct.iso E (fun a : A ↦ nerve (J a)) ≪≫
      Types.coproductIso.{u, u} (fun a : A ↦ (nerve (J a)).obj d)).toEquiv
  let φ : (Σ a : A, (nerve (J a)).obj d) → (nerve (Σ a : A, J a)).obj d :=
    fun p ↦ (nerveSigmaHom J).app d (e.symm p)
  suffices h : Function.Bijective φ by
    have hcomp : φ ∘ e = (nerveSigmaHom J).app d := by
      funext x
      exact congrArg ((nerveSigmaHom J).app d) (e.symm_apply_apply x)
    exact hcomp ▸ h.comp e.bijective
  have hval : ∀ (a : A) (x : (nerve (J a)).obj d),
      φ ⟨a, x⟩ = (nerveMap (CategoryTheory.Sigma.incl a)).app d x := by
    intro a x
    have hι : e.symm ⟨a, x⟩ = (Limits.Sigma.ι (fun b : A ↦ nerve (J b)) a).app d x := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact (eval_coproductIso_apply (fun b : A ↦ nerve (J b)) d a x).symm
    dsimp only [φ]
    rw [hι]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (Limits.Sigma.ι_comp_desc (fun b ↦ nerveMap (CategoryTheory.Sigma.incl b)) a) d) x
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ hxy
    rw [hval, hval] at hxy
    have h0 : (⟨a, x.obj 0⟩ : Σ c : A, J c) = ⟨b, y.obj 0⟩ :=
      CategoryTheory.Functor.congr_obj hxy 0
    obtain rfl : a = b := congrArg Sigma.fst h0
    exact congrArg (Sigma.mk a) (sigma_incl_comp_inj hxy)
  · intro s
    let a : A := (s.obj 0).1
    have hfst : ∀ i : Fin (d.unop.len + 1), (s.obj i).1 = a :=
      fun i ↦ sigmaHom_fst_eq (s.map (homOfLE (Nat.zero_le i.val)))
    let objFun : Fin (d.unop.len + 1) → J a := fun i ↦ cast (congrArg J (hfst i)) (s.obj i).2
    have hobj : ∀ i : Fin (d.unop.len + 1), (⟨a, objFun i⟩ : Σ c, J c) = s.obj i := by
      intro i
      refine Sigma.ext (hfst i).symm ?_
      exact cast_heq (congrArg J (hfst i)) (s.obj i).2
    let liftHom : ∀ {i j : Fin (d.unop.len + 1)} (f : i ⟶ j), objFun i ⟶ objFun j := by
      intro i j f
      let m : (⟨a, objFun i⟩ : Σ c, J c) ⟶ ⟨a, objFun j⟩ :=
        eqToHom (hobj i) ≫ s.map f ≫ eqToHom (hobj j).symm
      change CategoryTheory.Sigma.SigmaHom ⟨a, objFun i⟩ ⟨a, objFun j⟩ at m
      exact match m with | .mk g => g
    have hlift : ∀ {i j : Fin (d.unop.len + 1)} (f : i ⟶ j),
        (CategoryTheory.Sigma.SigmaHom.mk (liftHom f) : (⟨a, objFun i⟩ : Σ c, J c) ⟶ ⟨a, objFun j⟩) =
          eqToHom (hobj i) ≫ s.map f ≫ eqToHom (hobj j).symm := by
      intro i j f
      dsimp only [liftHom]
      generalize eqToHom (hobj i) ≫ s.map f ≫ eqToHom (hobj j).symm = m
      change CategoryTheory.Sigma.SigmaHom ⟨a, objFun i⟩ ⟨a, objFun j⟩ at m
      cases m
      rfl
    let x : (nerve (J a)).obj d :=
      { obj := objFun
        map := fun f ↦ liftHom f
        map_id := fun i ↦ by
          apply CategoryTheory.Sigma.SigmaHom.mk.inj
          rw [hlift, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
          rfl
        map_comp := fun {i j k} f g ↦ by
          apply CategoryTheory.Sigma.SigmaHom.mk.inj
          have hcomp :
              (CategoryTheory.Sigma.incl (C := J) a).map (liftHom f ≫ liftHom g) =
              (CategoryTheory.Sigma.incl (C := J) a).map (liftHom f) ≫
                (CategoryTheory.Sigma.incl (C := J) a).map (liftHom g) :=
            (CategoryTheory.Sigma.incl (C := J) a).map_comp (liftHom f) (liftHom g)
          change (CategoryTheory.Sigma.incl (C := J) a).map (liftHom (f ≫ g)) =
            (CategoryTheory.Sigma.incl (C := J) a).map (liftHom f ≫ liftHom g)
          rw [hcomp]
          have h1 := hlift (f ≫ g)
          have h2 := hlift f
          have h3 := hlift g
          change (CategoryTheory.Sigma.incl (C := J) a).map (liftHom (f ≫ g)) = _ at h1
          change (CategoryTheory.Sigma.incl (C := J) a).map (liftHom f) = _ at h2
          change (CategoryTheory.Sigma.incl (C := J) a).map (liftHom g) = _ at h3
          rw [h1, h2, h3, CategoryTheory.Functor.map_comp]
          simp }
    refine ⟨⟨a, x⟩, ?_⟩
    rw [hval]
    refine CategoryTheory.Functor.ext hobj (fun i j f ↦ ?_)
    exact hlift f

instance : IsIso (nerveSigmaHom J) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  exact (isIso_iff_bijective _).2 (nerveSigmaHom_app_bijective J d)

/-- The canonical isomorphism identifying the coproduct of nerves with the nerve of the
categorical disjoint union `Σ a, J a`. -/
def nerveSigmaIso : (∐ fun a : A ↦ nerve (J a)) ≅ nerve (Σ a : A, J a) :=
  asIso (nerveSigmaHom J)

@[reassoc] theorem nerveSigmaIso_ι_hom (a : A) :
    Limits.Sigma.ι (fun b : A ↦ nerve (J b)) a ≫ (nerveSigmaIso J).hom =
      nerveMap (CategoryTheory.Sigma.incl a) :=
  Limits.Sigma.ι_comp_desc (fun b ↦ nerveMap (CategoryTheory.Sigma.incl b)) a

/-- Universe lift commutes with small coproducts of simplicial sets. -/
def uliftCoproductHom {A : Type u} (K : A → SSet.{u}) :
    (∐ fun a : ULift.{u + 1} A ↦ SSet.uliftFunctor.{u + 1, u}.obj (K a.down)) ⟶
      SSet.uliftFunctor.{u + 1, u}.obj (∐ K) :=
  Limits.Sigma.desc fun a ↦ SSet.uliftFunctor.{u + 1, u}.map (Limits.Sigma.ι K a.down)

private theorem uliftCoproductHom_app_bijective {A : Type u} (K : A → SSet.{u})
    (d : SimplexCategoryᵒᵖ) : Function.Bijective ((uliftCoproductHom K).app d) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let E1 := (evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d
  let E0 := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let eL : (∐ fun a : ULift.{u + 1} A ↦ L.obj (K a.down)).obj d ≃
      Σ a : ULift.{u + 1} A, (L.obj (K a.down)).obj d :=
    (PreservesCoproduct.iso E1 _ ≪≫ Types.coproductIso.{u + 1, u + 1} _).toEquiv
  let eR : (∐ K).obj d ≃ Σ a : A, (K a).obj d :=
    (PreservesCoproduct.iso E0 K ≪≫ Types.coproductIso.{u, u} _).toEquiv
  let eRU : (L.obj (∐ K)).obj d ≃ ULift.{u + 1} (Σ a : A, (K a).obj d) :=
    Equiv.ulift.trans (eR.trans Equiv.ulift.symm)
  let φ : (Σ a : ULift.{u + 1} A, (L.obj (K a.down)).obj d) →
      ULift.{u + 1} (Σ a : A, (K a).obj d) :=
    fun p ↦ eRU ((uliftCoproductHom K).app d (eL.symm p))
  suffices h : Function.Bijective φ by
    have hcomp : (eRU.symm ∘ φ) ∘ eL = (uliftCoproductHom K).app d := by
      funext x
      change eRU.symm (eRU ((uliftCoproductHom K).app d (eL.symm (eL x)))) = _
      rw [eRU.symm_apply_apply, eL.symm_apply_apply]
    exact hcomp ▸ (eRU.symm.bijective.comp h).comp eL.bijective
  have hval : ∀ (a : ULift.{u + 1} A) (x : (L.obj (K a.down)).obj d),
      φ ⟨a, x⟩ = ULift.up ⟨a.down, x.down⟩ := by
    intro a x
    have hι : eL.symm ⟨a, x⟩ =
        (Limits.Sigma.ι (fun b : ULift.{u + 1} A ↦ L.obj (K b.down)) a).app d x := by
      apply eL.injective
      rw [Equiv.apply_symm_apply]
      exact (eval_coproductIso_apply (fun b : ULift.{u + 1} A ↦ L.obj (K b.down)) d a x).symm
    dsimp only [φ]
    rw [hι]
    have hdesc := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Limits.Sigma.ι_comp_desc (fun b : ULift.{u + 1} A ↦
        L.map (Limits.Sigma.ι K b.down)) a) d) x
    change eRU (((Limits.Sigma.ι (fun b : ULift.{u + 1} A ↦ L.obj (K b.down)) a ≫
        Limits.Sigma.desc (fun b : ULift.{u + 1} A ↦ L.map (Limits.Sigma.ι K b.down))).app d) x) = _
    rw [hdesc]
    change ULift.up (eR ((Limits.Sigma.ι K a.down).app d x.down)) = _
    exact congrArg ULift.up (eval_coproductIso_apply K d a.down x.down)
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ hxy
    rw [hval, hval] at hxy
    have h := ULift.up.inj hxy
    obtain rfl : a = b := ULift.ext (congrArg Sigma.fst h)
    exact congrArg (Sigma.mk a) (ULift.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  · rintro ⟨⟨a, x⟩⟩
    exact ⟨⟨ULift.up a, ULift.up x⟩, hval (ULift.up a) (ULift.up x)⟩

instance {A : Type u} (K : A → SSet.{u}) : IsIso (uliftCoproductHom K) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  exact (isIso_iff_bijective _).2 (uliftCoproductHom_app_bijective K d)

/-- Canonical isomorphism identifying a coproduct of universe-lifted simplicial sets with the
universe lift of the coproduct. -/
def uliftCoproductIso {A : Type u} (K : A → SSet.{u}) :
    (∐ fun a : ULift.{u + 1} A ↦ SSet.uliftFunctor.{u + 1, u}.obj (K a.down)) ≅
      SSet.uliftFunctor.{u + 1, u}.obj (∐ K) :=
  asIso (uliftCoproductHom K)

@[reassoc] theorem uliftCoproductIso_ι_hom {A : Type u} (K : A → SSet.{u}) (a : ULift.{u + 1} A) :
    Limits.Sigma.ι (fun b : ULift.{u + 1} A ↦ SSet.uliftFunctor.{u + 1, u}.obj (K b.down)) a ≫
        (uliftCoproductIso K).hom =
      SSet.uliftFunctor.{u + 1, u}.map (Limits.Sigma.ι K a.down) :=
  Limits.Sigma.ι_comp_desc (fun b : ULift.{u + 1} A ↦
    SSet.uliftFunctor.{u + 1, u}.map (Limits.Sigma.ι K b.down)) a

/-- Universe-lifted nerve-of-sigma isomorphism. -/
def liftedNerveSigmaIso :
    (∐ fun a : ULift.{u + 1} A ↦ SSet.uliftFunctor.{u + 1, u}.obj (nerve (J a.down))) ≅
      SSet.uliftFunctor.{u + 1, u}.obj (nerve (Σ a : A, J a)) :=
  uliftCoproductIso (fun a ↦ nerve (J a)) ≪≫ SSet.uliftFunctor.{u + 1, u}.mapIso (nerveSigmaIso J)

@[reassoc] theorem liftedNerveSigmaIso_ι_hom (a : ULift.{u + 1} A) :
    Limits.Sigma.ι (fun b : ULift.{u + 1} A ↦
        SSet.uliftFunctor.{u + 1, u}.obj (nerve (J b.down))) a ≫
        (liftedNerveSigmaIso J).hom =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap (CategoryTheory.Sigma.incl a.down)) := by
  rw [liftedNerveSigmaIso, Iso.trans_hom, ← Category.assoc,
    uliftCoproductIso_ι_hom (fun b ↦ nerve (J b)) a,
    Functor.mapIso_hom, ← Functor.map_comp, nerveSigmaIso_ι_hom]

/-- Universe-lift identification of the discrete nerve on `ULift A`. -/
def uliftDiscreteNerveIso (A : Type u) :
    nerve (Discrete (ULift.{u + 1} A)) ≅ SSet.uliftFunctor.{u + 1, u}.obj (nerve (Discrete A)) :=
  discreteNerveIsoCoproduct (ULift.{u + 1} A) ≪≫
    Limits.Sigma.mapIso (fun _ ↦ (uliftStdIso.{u, u + 1} ⦋0⦌).symm) ≪≫
    uliftCoproductIso (fun _ : A ↦ (Δ[0] : SSet.{u})) ≪≫
    SSet.uliftFunctor.{u + 1, u}.mapIso (discreteNerveIsoCoproduct A).symm

@[reassoc] theorem discreteNerveVertex_comp_uliftDiscreteNerveIso (A : Type u)
    (a : ULift.{u + 1} A) :
    discreteNerveVertex (ULift.{u + 1} A) a ≫ (uliftDiscreteNerveIso A).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map (discreteNerveVertex A a.down) := by
  rw [uliftDiscreteNerveIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [discreteNerveVertex_comp_hom]
  change ((Limits.Sigma.ι (fun _ : ULift.{u + 1} A ↦ (Δ[0] : SSet.{u + 1})) a ≫
      Limits.Sigma.map (fun _ : ULift.{u + 1} A ↦ (uliftStdIso.{u, u + 1} ⦋0⦌).inv)) ≫
      (uliftCoproductIso (fun _ : A ↦ (Δ[0] : SSet.{u}))).hom) ≫
      SSet.uliftFunctor.{u + 1, u}.map (discreteNerveIsoCoproduct A).inv = _
  rw [Limits.Sigma.ι_map, Category.assoc, Category.assoc]
  congr 1
  rw [uliftCoproductIso_ι_hom_assoc (fun _ : A ↦ (Δ[0] : SSet.{u})) a,
    ← Functor.map_comp, discreteNerveIsoCoproduct_inv_comp_ι]

/-- Public isomorphism identifying the universe lift of a left cone with the left cone on the
lifted shape. -/
def uliftLeftConeIso (K : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj (simplicialLeftCone K) ≅
      simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj K) :=
  uliftJoinIso (Δ[0] : SSet.{u}) K ≪≫
    simplicialJoinBifunctor.mapIso ((uliftStdIso.{u, u + 1} ⦋0⦌).prod (Iso.refl _))

@[reassoc] theorem uliftLeftConeIso_inr (K : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.map (simplicialLeftConeDiagram.app K) ≫
        (uliftLeftConeIso K).hom =
      simplicialLeftConeDiagram.app (SSet.uliftFunctor.{u + 1, u}.obj K) := by
  rw [uliftLeftConeIso, Iso.trans_hom, ← Category.assoc]
  change (SSet.uliftFunctor.{u + 1, u}.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K) ≫
      (uliftJoinIso (Δ[0] : SSet.{u}) K).hom) ≫ _ = _
  rw [uliftJoinIso_inr]
  exact (simplicialJoinInr_naturality (uliftStdIso.{u, u + 1} ⦋0⦌).hom (𝟙 _)).trans
    (Category.id_comp _)

@[reassoc] theorem uliftLeftConeIso_inl (K : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.map (simplicialLeftConePoint.app K) ≫
        (uliftLeftConeIso K).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialLeftConePoint.app (SSet.uliftFunctor.{u + 1, u}.obj K) := by
  rw [uliftLeftConeIso, Iso.trans_hom, ← Category.assoc]
  change (SSet.uliftFunctor.{u + 1, u}.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
      (uliftJoinIso (Δ[0] : SSet.{u}) K).hom) ≫ _ = _
  rw [uliftJoinIso_inl]
  exact simplicialJoinInl_naturality (uliftStdIso.{u, u + 1} ⦋0⦌).hom (𝟙 _)

end NerveSigma

/-! ### Cone-level dual of HTT Proposition 4.4.1.1 -/

section DualCoproductSpan

private theorem simplicialLeftConeOpIso_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) ≫
        (simplicialLeftConeOpIso L).hom =
      (simplicialLeftConeOpIso K).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [simplicialLeftConeOpIso, simplicialLeftConeOpIso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc]
  have h1 : SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) ≫
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) L).hom =
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) := by
    have hnat := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) f
    rwa [CategoryTheory.Functor.map_id] at hnat
  rw [h1, Category.assoc, Category.assoc]
  congr 1
  change simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) ≫
      simplicialJoinBifunctor.map (𝟙 L.op ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).hom) =
    simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).hom) ≫
      simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  rw [joinMap_comp, joinMap_comp, Category.comp_id, Category.id_comp, Category.id_comp,
    Category.comp_id]

private theorem simplicialLeftConeOpIso_inv_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialLeftConeOpIso L).inv =
      (simplicialLeftConeOpIso K).inv ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
  apply (cancel_mono (simplicialLeftConeOpIso L).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    simplicialLeftConeOpIso_naturality f, Iso.inv_hom_id_assoc]

private theorem simplicialLeftConeOpIso_point (K : SSet.{u}) :
    SSet.opFunctor.map (simplicialLeftConePoint.app K) ≫ (simplicialLeftConeOpIso K).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInr K.op (Δ[0] : SSet.{u}) := by
  rw [simplicialLeftConeOpIso, Iso.trans_hom, ← Category.assoc]
  change (SSet.opFunctor.map
      (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫
    (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom) ≫ _ = _
  rw [simplicialJoinOpIso_inl]
  exact simplicialJoinInr_naturality (𝟙 K.op) (SSet.stdSimplex.opIso ⦋0⦌).hom

private theorem isColimitDiagram_iff_of_iso {K K' C : SSet.{u}} [C.Quasicategory]
    (e : K ≅ K') (q : simplicialRightCone K' ⟶ C) :
    IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q) ↔
      IsColimitDiagram q :=
  (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) q).symm

/-- **Cone-level dual of HTT Proposition 4.4.1.1.** Given a quasicategory `C`, a family of
diagrams `p α : K α ⟶ C`, limit cones `pBar α : Δ⁰ ⋆ K α ⟶ C` extending `p α`, and any cone
`qBar` over `∐ α, (Δ⁰ ⋆ K α)` extending `Sigma.desc pBar`, the restriction of `qBar` to `∐ K`
is a limit diagram if and only if its restriction to the discrete cone points is a product
diagram. -/
theorem isLimitDiagram_coproductLimitSpan_iff {A : Type u} {K : A → SSet.{u}}
    {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialLeftCone (K α) ⟶ C)
    (hrest : ∀ α : A, simplicialLeftConeDiagram.app (K α) ≫ pBar α = p α)
    (hlim : ∀ α : A, IsLimitDiagram (pBar α))
    (qBar : simplicialLeftCone (∐ fun α : A ↦ simplicialLeftCone (K α)) ⟶ C)
    (hq : simplicialLeftConeDiagram.app _ ≫ qBar = Limits.Sigma.desc pBar) :
    IsLimitDiagram
        (simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ Limits.Sigma.map (fun α ↦ simplicialLeftConeDiagram.app (K α))) ≫
          qBar) ↔
      IsProductDiagram
        (simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ
              ((discreteNerveIsoCoproduct A).hom ≫
                Limits.Sigma.map (fun α ↦ simplicialLeftConePoint.app (K α)))) ≫
          qBar) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let pOp : ∀ α : A, (K α).op ⟶ C.op := fun α ↦ SSet.opFunctor.map (p α)
  let pBarOp : ∀ α : A, simplicialJoin (K α).op (Δ[0] : SSet.{u}) ⟶ C.op :=
    fun α ↦ oppositeLimitConeDiagram (pBar α)
  have hrestOp : ∀ α : A, simplicialJoinInl (K α).op (Δ[0] : SSet.{u}) ≫ pBarOp α = pOp α := by
    intro α
    change simplicialRightConeDiagram.app (K α).op ≫ (simplicialLeftConeOpIso (K α)).inv ≫
      SSet.opFunctor.map (pBar α) = _
    rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp, hrest α]
  have hcolimOp : ∀ α : A, IsColimitDiagram (pBarOp α) :=
    fun α ↦ (isLimitDiagram_iff_isColimitDiagram_opposite (pBar α)).1 (hlim α)
  let eTop : (∐ fun α : A ↦ simplicialJoin (K α).op (Δ[0] : SSet.{u})) ≅
      (∐ fun α : A ↦ simplicialLeftCone (K α)).op :=
    Limits.Sigma.mapIso (fun α ↦ (simplicialLeftConeOpIso (K α)).symm) ≪≫
      (coproductOpIso (fun α ↦ simplicialLeftCone (K α))).symm
  let qOp : simplicialJoin (∐ fun α : A ↦ simplicialJoin (K α).op (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C.op :=
    simplicialJoinBifunctor.map (eTop.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ oppositeLimitConeDiagram qBar
  have hqOp : simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ qOp = Limits.Sigma.desc pBarOp := by
    dsimp only [qOp]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    change eTop.hom ≫ simplicialRightConeDiagram.app (∐ fun α : A ↦ simplicialLeftCone (K α)).op ≫
      (simplicialLeftConeOpIso (∐ fun α : A ↦ simplicialLeftCone (K α))).inv ≫
      SSet.opFunctor.map qBar = _
    rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp, hq]
    apply Limits.Sigma.hom_ext
    intro α
    rw [Limits.Sigma.ι_comp_desc]
    dsimp only [eTop]
    rw [Iso.trans_hom]
    change (Limits.Sigma.ι _ α ≫
        Limits.Sigma.map (fun β ↦ (simplicialLeftConeOpIso (K β)).inv)) ≫
        (coproductOpIso (fun β ↦ simplicialLeftCone (K β))).inv ≫
        SSet.opFunctor.map (Limits.Sigma.desc pBar) = _
    rw [Limits.Sigma.ι_map, Category.assoc]
    have hcop : (coproductOpIso (fun β ↦ simplicialLeftCone (K β))).inv ≫
        SSet.opFunctor.map (Limits.Sigma.desc pBar) =
        Limits.Sigma.desc (fun β ↦ SSet.opFunctor.map (pBar β)) := by
      apply Limits.Sigma.hom_ext
      intro β
      rw [Limits.Sigma.ι_comp_desc]
      have hι := coproductOpIso_ι_hom (fun γ ↦ simplicialLeftCone (K γ)) β
      rw [← hι, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
        Limits.Sigma.ι_comp_desc]
    rw [hcop, Limits.Sigma.ι_comp_desc]
    rfl
  let c : (simplicialUndercategory (Limits.Sigma.desc pBarOp)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (Limits.Sigma.desc pBarOp)).symm ⟨qOp, hqOp⟩
  have hspan := isInfinityColimit_coproductColimitSpan_iff pOp pBarOp hrestOp hcolimOp c
  have hL : IsInfinityColimit (Limits.Sigma.desc pOp)
        ((coproductColimitLeftMap pOp pBarOp hrestOp).app (op ⦋0⦌) c) ↔
      IsLimitDiagram
        (simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ Limits.Sigma.map (fun α ↦ simplicialLeftConeDiagram.app (K α))) ≫
          qBar) := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    have hdiag : (simplicialUndercategoryVertexEquiv (Limits.Sigma.desc pOp)
          ((coproductColimitLeftMap pOp pBarOp hrestOp).app (op ⦋0⦌) c)).val =
        simplicialJoinBifunctor.map
          ((coproductOpIso K).symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          oppositeLimitConeDiagram
            (simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u}) ×ₘ Limits.Sigma.map (fun α ↦ simplicialLeftConeDiagram.app (K α))) ≫
              qBar) := by
      rw [simplicialUndercategoryVertexEquiv_apply_val]
      have hmap : SSet.yonedaEquiv.symm
            ((coproductColimitLeftMap pOp pBarOp hrestOp).app (op ⦋0⦌) c) =
          SSet.yonedaEquiv.symm c ≫ coproductColimitLeftMap pOp pBarOp hrestOp := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hmap]
      dsimp only [coproductColimitLeftMap]
      refine (simplicialUndercategoryHomEquiv_change
        (r := Limits.Sigma.desc pOp) (Limits.Sigma.desc pBarOp)
        (Limits.Sigma.map (fun α ↦ simplicialJoinInl (K α).op (Δ[0] : SSet.{u}))) (𝟙 C.op) _
        (SSet.yonedaEquiv.symm c)).trans ?_
      rw [Category.comp_id]
      have hcval : (simplicialUndercategoryHomEquiv (Limits.Sigma.desc pBarOp) (Δ[0] : SSet.{u})
          (SSet.yonedaEquiv.symm c)).val = qOp := by
        rw [← simplicialUndercategoryVertexEquiv_apply_val]
        exact congrArg Subtype.val
          ((simplicialUndercategoryVertexEquiv (Limits.Sigma.desc pBarOp)).apply_symm_apply ⟨qOp, hqOp⟩)
      rw [hcval]
      dsimp only [qOp, oppositeLimitConeDiagram]
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc,
        ← Category.assoc ((simplicialLeftConeOpIso _).inv),
        ← simplicialLeftConeOpIso_inv_naturality,
        ← Category.assoc, ← Category.assoc,
        joinMap_comp, joinMap_comp, Category.id_comp]
      congr 2
      apply congrArg simplicialJoinBifunctor.map
      apply congrArg (· ×ₘ 𝟙 (Δ[0] : SSet.{u}))
      apply Limits.Sigma.hom_ext
      intro α
      rw [sigma_ι_map_assoc]
      dsimp only [eTop]
      rw [Iso.trans_hom]
      change simplicialJoinInl (K α).op (Δ[0] : SSet.{u}) ≫
          (Limits.Sigma.ι (fun β ↦ simplicialJoin (K β).op (Δ[0] : SSet.{u})) α ≫
            Limits.Sigma.map (fun β ↦ (simplicialLeftConeOpIso (K β)).inv)) ≫
          (coproductOpIso (fun β ↦ simplicialLeftCone (K β))).inv = _
      rw [Limits.Sigma.ι_map, Category.assoc, ← Category.assoc]
      have h1 : simplicialJoinInl (K α).op (Δ[0] : SSet.{u}) ≫ (simplicialLeftConeOpIso (K α)).inv =
          SSet.opFunctor.map (simplicialLeftConeDiagram.app (K α)) :=
        simplicialLeftConeOpIso_inv_diagram (K α)
      rw [h1]
      apply (cancel_mono (coproductOpIso (fun β ↦ simplicialLeftCone (K β))).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h2 := coproductOpIso_ι_hom (fun β ↦ simplicialLeftCone (K β)) α
      have h3 := coproductOpIso_ι_hom K α
      rw [Category.assoc, Iso.symm_hom, ← Category.assoc (Limits.Sigma.ι _ α), ← h3,
        Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
        ← Functor.map_comp, Limits.Sigma.ι_map, Functor.map_comp, Category.assoc, h2]
    rw [hdiag, isColimitDiagram_iff_of_iso (coproductOpIso K).symm,
      isLimitDiagram_iff_isColimitDiagram_opposite]
  have hR : IsCoproduct (fun α ↦ rightConePoint (pBarOp α))
        ((coproductColimitRightMap pBarOp).app (op ⦋0⦌) c) ↔
      IsProductDiagram
        (simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ
              ((discreteNerveIsoCoproduct A).hom ≫
                Limits.Sigma.map (fun α ↦ simplicialLeftConePoint.app (K α)))) ≫
          qBar) := by
    change IsInfinityColimit _ _ ↔ IsLimitDiagram _
    rw [isInfinityColimit_iff_isColimitDiagram]
    have hdiag : (simplicialUndercategoryVertexEquiv
          (discreteDiagram (fun α ↦ rightConePoint (pBarOp α)))
          ((coproductColimitRightMap pBarOp).app (op ⦋0⦌) c)).val =
        simplicialJoinBifunctor.map
          ((discreteNerveOpIso A).symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          oppositeLimitConeDiagram
            (simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u}) ×ₘ
                ((discreteNerveIsoCoproduct A).hom ≫
                  Limits.Sigma.map (fun α ↦ simplicialLeftConePoint.app (K α)))) ≫
              qBar) := by
      rw [simplicialUndercategoryVertexEquiv_apply_val]
      have hmap : SSet.yonedaEquiv.symm ((coproductColimitRightMap pBarOp).app (op ⦋0⦌) c) =
          SSet.yonedaEquiv.symm c ≫ coproductColimitRightMap pBarOp := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hmap]
      dsimp only [coproductColimitRightMap]
      refine (simplicialUndercategoryHomEquiv_change
        (r := discreteDiagram (fun α ↦ rightConePoint (pBarOp α)))
        (Limits.Sigma.desc pBarOp)
        ((discreteNerveIsoCoproduct A).hom ≫
          Limits.Sigma.map (fun α ↦ simplicialJoinInr (K α).op (Δ[0] : SSet.{u})))
        (𝟙 C.op) _ (SSet.yonedaEquiv.symm c)).trans ?_
      rw [Category.comp_id]
      have hcval : (simplicialUndercategoryHomEquiv (Limits.Sigma.desc pBarOp) (Δ[0] : SSet.{u})
          (SSet.yonedaEquiv.symm c)).val = qOp := by
        rw [← simplicialUndercategoryVertexEquiv_apply_val]
        exact congrArg Subtype.val
          ((simplicialUndercategoryVertexEquiv (Limits.Sigma.desc pBarOp)).apply_symm_apply ⟨qOp, hqOp⟩)
      rw [hcval]
      dsimp only [qOp, oppositeLimitConeDiagram]
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc,
        ← Category.assoc ((simplicialLeftConeOpIso _).inv),
        ← simplicialLeftConeOpIso_inv_naturality,
        ← Category.assoc, ← Category.assoc,
        joinMap_comp, joinMap_comp, Category.id_comp]
      congr 2
      apply congrArg simplicialJoinBifunctor.map
      apply congrArg (· ×ₘ 𝟙 (Δ[0] : SSet.{u}))
      rw [← Iso.cancel_iso_hom_left (discreteNerveIsoCoproduct A).symm]
      apply Limits.Sigma.hom_ext
      intro α
      rw [Iso.symm_hom, ← Category.assoc, ← Category.assoc,
        discreteNerveIsoCoproduct_inv_comp_ι, ← Category.assoc, ← Category.assoc,
        discreteNerveIsoCoproduct_inv_comp_ι, discreteNerveVertex_comp_hom, Category.assoc,
        sigma_ι_map_assoc]
      dsimp only [eTop]
      rw [Iso.trans_hom]
      change simplicialJoinInr (K α).op (Δ[0] : SSet.{u}) ≫
          (Limits.Sigma.ι (fun β ↦ simplicialJoin (K β).op (Δ[0] : SSet.{u})) α ≫
            Limits.Sigma.map (fun β ↦ (simplicialLeftConeOpIso (K β)).inv)) ≫
          (coproductOpIso (fun β ↦ simplicialLeftCone (K β))).inv = _
      rw [Limits.Sigma.ι_map, Category.assoc, ← Category.assoc]
      have hpt : simplicialJoinInr (K α).op (Δ[0] : SSet.{u}) ≫ (simplicialLeftConeOpIso (K α)).inv =
          (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialLeftConePoint.app (K α)) := by
        rw [Iso.comp_inv_eq, Category.assoc, simplicialLeftConeOpIso_point, Iso.inv_hom_id_assoc]
      rw [hpt, Category.assoc]
      have hv : discreteNerveVertex A α ≫ (discreteNerveOpIso A).inv =
          (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (discreteNerveVertex A α) := by
        let X : A → (nerve (Discrete A)) _⦋0⦌ := fun a ↦ SSet.yonedaEquiv (discreteNerveVertex A a)
        have hid : discreteDiagram X = 𝟙 (nerve (Discrete A)) := by
          rw [← Iso.cancel_iso_hom_left (discreteNerveIsoCoproduct A).symm]
          apply Limits.Sigma.hom_ext
          intro a
          rw [Iso.symm_hom, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
            discreteNerveVertex_comp_discreteDiagram, Category.comp_id, Equiv.symm_apply_apply]
          exact (discreteNerveIsoCoproduct_inv_comp_ι A a).symm
        have hop := discreteNerveOpIso_inv_comp_op_discreteDiagram X
        rw [hid, CategoryTheory.Functor.map_id, Category.comp_id] at hop
        rw [hop, discreteNerveVertex_comp_discreteDiagram]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, LeanFormalizations.Quasicategories.yonedaEquiv_map_op]
      have hdv : discreteNerveVertex A α ≫
          (discreteNerveIsoCoproduct A).hom ≫
          Limits.Sigma.map (fun β ↦ simplicialLeftConePoint.app (K β)) =
          simplicialLeftConePoint.app (K α) ≫
            Limits.Sigma.ι (fun β ↦ simplicialLeftCone (K β)) α := by
        rw [← Category.assoc, discreteNerveVertex_comp_hom, Limits.Sigma.ι_map]
      rw [Iso.symm_hom, ← Category.assoc (discreteNerveVertex A α), hv, Category.assoc,
        ← Functor.map_comp, hdv, Functor.map_comp]
      apply (cancel_mono (coproductOpIso (fun β ↦ simplicialLeftCone (K β))).hom).1
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h2 := coproductOpIso_ι_hom (fun β ↦ simplicialLeftCone (K β)) α
      rw [Category.assoc, Category.assoc, h2]
    rw [hdiag, isColimitDiagram_iff_of_iso (discreteNerveOpIso A).symm,
      isLimitDiagram_iff_isColimitDiagram_opposite]
  exact hL.symm.trans (hspan.trans hR)

end DualCoproductSpan

/-! ### Restricted-sieve branch cones and space-valued limit decomposition -/

section WielandLimits

open SieveComponents

variable (p : ℕ) [Fact p.Prime]

/-- The lifted isomorphism identifying the coproduct of opposite standard orbit-chart sieve
slice nerves with the lifted nerve of `(restrictedOver R)ᵒᵖ`. -/
def restrictedOverOpNerveIso {X : FiniteSite p} (R : Sieve X) :
    (∐ fun c : ULift.{1} (Branch p X) ↦
        SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)) ≅
      SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver R)ᵒᵖ) :=
  liftedNerveSigmaIso (fun c : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ) ≪≫
    SSet.uliftFunctor.{1, 0}.mapIso (nerveFunctor.mapIso (orbitSliceOverOpIso R))

/-- The canonical cocone inside `WielandSieveSlice (orbitChartSieve p ⊤ c)` over the `R`-slice
with apex the identity arrow on `⟨finiteOrbitLevel p X c⟩`. -/
def orbitBranchSliceCocone {X : FiniteSite p} (R : Sieve X) (c : Branch p X) :
    Cocone (sieveSliceIncl (orbitChartSieve_mono p (le_top : R ≤ ⊤) c)) where
  pt := ⟨Over.mk (𝟙 (⟨finiteOrbitLevel p X c⟩ : WielandObj p)),
    (mem_orbitChartSieve p (⊤ : Sieve X) c _).2 trivial⟩
  ι :=
    { app := fun z ↦ ObjectProperty.homMk (Over.homMk z.obj.hom (Category.comp_id _))
      naturality := fun z w f ↦ by
        apply ObjectProperty.hom_ext
        apply Over.OverMorphism.ext
        exact (Over.w f.hom).trans (Category.comp_id _).symm }

/-- The simplicial left cone map from the `R`-slice nerve on branch `c` into the top-slice nerve
on branch `c`. -/
def orbitBranchLeftConeMap {X : FiniteSite p} (R : Sieve X) (c : Branch p X) :
    simplicialLeftCone (nerve (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ) ⟶
      nerve (WielandSieveSlice (orbitChartSieve p (⊤ : Sieve X) c))ᵒᵖ :=
  nerveLeftCone (orbitBranchSliceCocone p R c).op

private theorem orbitBranchLeftConeMap_comp_source {X : FiniteSite p} (R : Sieve X) (c : Branch p X) :
    orbitBranchLeftConeMap p R c ≫
        nerveMap (wielandSieveSliceSource (orbitChartSieve p (⊤ : Sieve X) c)).op =
      nerveLeftCone (wielandSieveSliceCocone (orbitChartSieve p R c)).op := by
  unfold orbitBranchLeftConeMap
  rw [nerveLeftCone_nerveMap]
  rfl

/-- Assemble all branch left-cone maps into a single map into the lifted top probe index. -/
def orbitBranchesConeToTop {X : FiniteSite p} (R : Sieve X) :
    (∐ fun c : ULift.{1} (Branch p X) ↦
        simplicialLeftCone
          (SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ))) ⟶
      SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ) :=
  Limits.Sigma.desc fun c ↦
    (uliftLeftConeIso _).inv ≫
      SSet.uliftFunctor.{1, 0}.map
        (orbitBranchLeftConeMap p R c.down ≫
          nerveMap (CategoryTheory.Sigma.incl
            (C := fun d : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p (⊤ : Sieve X) d))ᵒᵖ)
            c.down) ≫
          nerveMap (orbitSliceOverOpIso (⊤ : Sieve X)).hom.toFunctor)

/-- The canonical branch cone for a diagram `F : ulift (nerve (WielandObj p)ᵒᵖ) ⟶ C`
over the orbit-chart sieve slice of branch `c`. -/
def orbitBranchCone {X : FiniteSite p} (R : Sieve X) (c : Branch p X)
    {C : SSet.{1}} (F : SSet.uliftFunctor.{1, 0}.obj (nerve (WielandObj p)ᵒᵖ) ⟶ C) :
    simplicialLeftCone
        (SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ)) ⟶ C :=
  (uliftLeftConeIso _).inv ≫
    SSet.uliftFunctor.{1, 0}.map (nerveLeftCone (wielandSieveSliceCocone (orbitChartSieve p R c)).op) ≫
    F

/-- Restriction of a top probe cone `q` to the discrete family of canonical orbit charts
`{finiteOrbitι p X c}`. -/
def orbitChartProductCone (X : FiniteSite p) {C : SSet.{1}}
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ C) :
    simplicialLeftCone (nerve (Discrete (ULift.{1} (Branch p X)))) ⟶ C :=
  simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{1}) ×ₘ
        ((uliftDiscreteNerveIso (Branch p X)).hom ≫
          SSet.uliftFunctor.{1, 0}.map (nerveMap (orbitChartTopInclusion p X)))) ≫
    q

theorem orbitChartProductCone_point (X : FiniteSite p) {C : SSet.{1}}
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ C) :
    simplicialLeftConePoint.app _ ≫ orbitChartProductCone p X q =
      simplicialLeftConePoint.app _ ≫ q := by
  unfold orbitChartProductCone
  rw [← Category.assoc]
  exact congrArg (· ≫ q) ((simplicialJoinInl_naturality _ _).trans (Category.id_comp _))

/-- Restriction of a top probe cone `q` to the eligible probes belonging to a sieve `R`. -/
def restrictedSieveSubcone {X : FiniteSite p} (R : Sieve X) {C : SSet.{1}}
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ C) :
    simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver R)ᵒᵖ)) ⟶ C :=
  simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{1}) ×ₘ
        SSet.uliftFunctor.{1, 0}.map (nerveMap (restrictedOverIncl (le_top : R ≤ ⊤)).op)) ≫
    q

theorem restrictedSieveSubcone_point {X : FiniteSite p} (R : Sieve X) {C : SSet.{1}}
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ C) :
    simplicialLeftConePoint.app _ ≫ restrictedSieveSubcone p R q =
      simplicialLeftConePoint.app _ ≫ q := by
  unfold restrictedSieveSubcone
  rw [← Category.assoc]
  exact congrArg (· ≫ q) ((simplicialJoinInl_naturality _ _).trans (Category.id_comp _))

/-- Unconditionally, a cone over all orbit probes into `X` is a limit diagram in `C` if and only if
its restriction to the canonical orbit charts `{finiteOrbitι p X c}` is a product diagram. -/
theorem isLimitDiagram_topProbeCone_iff_product (X : FiniteSite p) {C : SSet.{1}} [C.Quasicategory]
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ C) :
    IsLimitDiagram q ↔ IsProductDiagram (orbitChartProductCone p X q) := by
  change IsLimitDiagram q ↔ IsLimitDiagram (orbitChartProductCone p X q)
  have hcof1 : IsCofinal (SSet.opFunctor.map (uliftDiscreteNerveIso (Branch p X)).hom) :=
    isCofinal_of_isIso _
  have hcof2 : IsCofinal (SSet.opFunctor.map
      (SSet.uliftFunctor.{1, 0}.map (nerveMap (orbitChartTopInclusion p X)))) := by
    change IsCofinal (SSet.uliftFunctor.{1, 0}.map
      (SSet.opFunctor.map (nerveMap (orbitChartTopInclusion p X))))
    exact (isCofinal_cofinalLift_iff _).2 (orbitChartTopInclusion_op_cofinal p X)
  have hcof : IsCofinal (SSet.opFunctor.map
      ((uliftDiscreteNerveIso (Branch p X)).hom ≫
        SSet.uliftFunctor.{1, 0}.map (nerveMap (orbitChartTopInclusion p X)))) := by
    rw [Functor.map_comp]
    exact hcof1.comp hcof2
  exact isLimitDiagram_restrict_iff_of_op_cofinal hcof q

private theorem orbitBranchesConeToTop_comp_proj {X : FiniteSite p} (R : Sieve X)
    {C : SSet.{1}} (F : SSet.uliftFunctor.{1, 0}.obj (nerve (WielandObj p)ᵒᵖ) ⟶ C) :
    orbitBranchesConeToTop p R ≫
        SSet.uliftFunctor.{1, 0}.map (nerveMap (restrictedOverProj (⊤ : Sieve X)).op) ≫ F =
      Limits.Sigma.desc fun c : ULift.{1} (Branch p X) ↦ orbitBranchCone p R c.down F := by
  apply Limits.Sigma.hom_ext
  intro c
  rw [orbitBranchesConeToTop, Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_comp_desc,
    orbitBranchCone]
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  congr 2
  have h1 : nerveMap (orbitSliceOverOpIso (⊤ : Sieve X)).hom.toFunctor ≫
      nerveMap (restrictedOverProj (⊤ : Sieve X)).op =
      nerveMap (orbitSliceSigmaProj (⊤ : Sieve X)) :=
    (orbitSliceOverOp_nerve (⊤ : Sieve X)).2
  rw [h1]
  have h2 : nerveMap (CategoryTheory.Sigma.incl
        (C := fun d : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p (⊤ : Sieve X) d))ᵒᵖ)
        c.down) ≫ nerveMap (orbitSliceSigmaProj (⊤ : Sieve X)) =
      nerveMap (wielandSieveSliceSource (orbitChartSieve p (⊤ : Sieve X) c.down)).op := rfl
  rw [h2, orbitBranchLeftConeMap_comp_source]

private theorem sigmaMap_diagram_comp_orbitBranchesConeToTop {X : FiniteSite p} (R : Sieve X) :
    Limits.Sigma.map (fun c : ULift.{1} (Branch p X) ↦
        simplicialLeftConeDiagram.app
          (SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ))) ≫
        orbitBranchesConeToTop p R =
      (restrictedOverOpNerveIso p R).hom ≫
        SSet.uliftFunctor.{1, 0}.map (nerveMap (restrictedOverIncl (le_top : R ≤ ⊤)).op) := by
  apply Limits.Sigma.hom_ext
  intro c
  rw [sigma_ι_map_assoc, orbitBranchesConeToTop, Limits.Sigma.ι_comp_desc]
  have hinr : simplicialLeftConeDiagram.app
      (SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)) ≫
      (uliftLeftConeIso (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)).inv =
      SSet.uliftFunctor.{1, 0}.map
        (simplicialLeftConeDiagram.app (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)) := by
    rw [Iso.comp_inv_eq]
    exact (uliftLeftConeIso_inr (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)).symm
  rw [← Category.assoc, hinr, restrictedOverOpNerveIso, Iso.trans_hom]
  change SSet.uliftFunctor.{1, 0}.map
        (simplicialLeftConeDiagram.app (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)) ≫ _ =
    Limits.Sigma.ι (fun b : ULift.{1} (Branch p X) ↦
      SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R b.down))ᵒᵖ)) c ≫
      ((liftedNerveSigmaIso (fun b : Branch p X ↦
          (WielandSieveSlice (orbitChartSieve p R b))ᵒᵖ)).hom ≫
        (SSet.uliftFunctor.{1, 0}.mapIso (nerveFunctor.mapIso (orbitSliceOverOpIso R))).hom) ≫ _
  rw [Category.assoc,
    liftedNerveSigmaIso_ι_hom_assoc (fun b : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p R b))ᵒᵖ) c,
    Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [← Category.assoc, ← Category.assoc, orbitBranchLeftConeMap,
    simplicialLeftConeDiagram_nerveLeftCone]
  change nerveMap ((sieveSliceIncl (orbitChartSieve_mono p (le_top : R ≤ ⊤) c.down)).op ⋙
      CategoryTheory.Sigma.incl
        (C := fun d : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p (⊤ : Sieve X) d))ᵒᵖ)
        c.down ⋙ (orbitSliceOverOpIso (⊤ : Sieve X)).hom.toFunctor) =
    nerveMap (CategoryTheory.Sigma.incl
        (C := fun d : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p R d))ᵒᵖ)
        c.down ⋙ (orbitSliceOverOpIso R).hom.toFunctor ⋙
      (restrictedOverIncl (le_top : R ≤ ⊤)).op)
  have hnat := orbitSliceOverOpIso_naturality (X := X) (le_top : R ≤ ⊤)
  have hcomp : (sieveSliceIncl (orbitChartSieve_mono p (le_top : R ≤ ⊤) c.down)).op ⋙
      CategoryTheory.Sigma.incl
        (C := fun d : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p (⊤ : Sieve X) d))ᵒᵖ)
        c.down =
      CategoryTheory.Sigma.incl
        (C := fun d : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p R d))ᵒᵖ)
        c.down ⋙ orbitSliceSigmaIncl (le_top : R ≤ ⊤) := rfl
  rw [← Functor.assoc, hcomp, Functor.assoc, hnat]

private theorem sigmaMap_point_comp_orbitBranchesConeToTop {X : FiniteSite p} (R : Sieve X) :
    ((discreteNerveIsoCoproduct (ULift.{1} (Branch p X))).hom ≫
      Limits.Sigma.map (fun c : ULift.{1} (Branch p X) ↦
        simplicialLeftConePoint.app
          (SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)))) ≫
        orbitBranchesConeToTop p R =
      (uliftDiscreteNerveIso (Branch p X)).hom ≫
        SSet.uliftFunctor.{1, 0}.map (nerveMap (orbitChartTopInclusion p X)) := by
  rw [← Iso.cancel_iso_hom_left (discreteNerveIsoCoproduct (ULift.{1} (Branch p X))).symm]
  apply Limits.Sigma.hom_ext
  intro c
  rw [Iso.symm_hom, ← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
    ← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
    discreteNerveVertex_comp_hom, Category.assoc, sigma_ι_map_assoc,
    orbitBranchesConeToTop, Limits.Sigma.ι_comp_desc,
    discreteNerveVertex_comp_uliftDiscreteNerveIso_assoc]
  have hinl : simplicialLeftConePoint.app
      (SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)) ≫
      (uliftLeftConeIso _).inv =
      (uliftStdIso.{0, 1} ⦋0⦌).inv ≫
        SSet.uliftFunctor.{1, 0}.map (simplicialLeftConePoint.app _) := by
    rw [Iso.comp_inv_eq, Category.assoc, uliftLeftConeIso_inl, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hinl, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  rw [← Category.assoc, ← Category.assoc, orbitBranchLeftConeMap,
    simplicialLeftConePoint_nerveLeftCone]
  have hv : nervePoint (orbitChartTopObj p X c.down) ≫
      nerveMap (CategoryTheory.Sigma.incl
        (C := fun d : Branch p X ↦ (WielandSieveSlice (orbitChartSieve p (⊤ : Sieve X) d))ᵒᵖ)
        c.down) ≫
      nerveMap (orbitSliceOverOpIso (⊤ : Sieve X)).hom.toFunctor =
      discreteNerveVertex (Branch p X) c.down ≫ nerveMap (orbitChartTopInclusion p X) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    apply nerveEquiv.injective
    change ((orbitSliceOverOpIso (⊤ : Sieve X)).hom.toFunctor.obj ⟨c.down, orbitChartTopObj p X c.down⟩) =
      (orbitChartTopInclusion p X).obj ⟨c.down⟩
    exact orbitSliceOverOpIso_top_obj p X c.down
  exact hv

/-- **Restricted-sieve product criterion.** If a cone `q` over all orbit probes into `X` has base
`F ∘ proj` and each canonical branch cone `orbitBranchCone p R c F` is limiting in `C`, then the
restriction of `q` to the eligible probes of `R` is limiting if and only if the restriction of `q`
to the canonical orbit charts `{finiteOrbitι p X c}` is a product diagram. -/
theorem isLimitDiagram_restrictedSieveSubcone_iff_product {X : FiniteSite p} (R : Sieve X)
    {C : SSet.{1}} [C.Quasicategory]
    (F : SSet.uliftFunctor.{1, 0}.obj (nerve (WielandObj p)ᵒᵖ) ⟶ C)
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ C)
    (hF : simplicialLeftConeDiagram.app _ ≫ q =
      SSet.uliftFunctor.{1, 0}.map (nerveMap (restrictedOverProj (⊤ : Sieve X)).op) ≫ F)
    (hbranch : ∀ c : Branch p X, IsLimitDiagram (orbitBranchCone p R c F)) :
    IsLimitDiagram (restrictedSieveSubcone p R q) ↔ IsProductDiagram (orbitChartProductCone p X q) := by
  let K : ULift.{1} (Branch p X) → SSet.{1} := fun c ↦
    SSet.uliftFunctor.{1, 0}.obj (nerve (WielandSieveSlice (orbitChartSieve p R c.down))ᵒᵖ)
  let pBar : ∀ c : ULift.{1} (Branch p X), simplicialLeftCone (K c) ⟶ C :=
    fun c ↦ orbitBranchCone p R c.down F
  let pDiag : ∀ c : ULift.{1} (Branch p X), K c ⟶ C :=
    fun c ↦ simplicialLeftConeDiagram.app (K c) ≫ pBar c
  let qBar : simplicialLeftCone (∐ fun c ↦ simplicialLeftCone (K c)) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ orbitBranchesConeToTop p R) ≫ q
  have hqBar : simplicialLeftConeDiagram.app _ ≫ qBar = Limits.Sigma.desc pBar := by
    dsimp only [qBar]
    have hnat : simplicialLeftConeDiagram.app (∐ fun c ↦ simplicialLeftCone (K c)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ orbitBranchesConeToTop p R) =
        orbitBranchesConeToTop p R ≫
          simplicialLeftConeDiagram.app (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) :=
      simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{1})) (orbitBranchesConeToTop p R)
    rw [← Category.assoc, hnat, Category.assoc, hF, orbitBranchesConeToTop_comp_proj]
  have hspan := isLimitDiagram_coproductLimitSpan_iff pDiag pBar (fun _ ↦ rfl)
    (fun c ↦ hbranch c.down) qBar hqBar
  have hL : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{1}) ×ₘ Limits.Sigma.map (fun c ↦ simplicialLeftConeDiagram.app (K c))) ≫ qBar =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ (restrictedOverOpNerveIso p R).hom) ≫
        restrictedSieveSubcone p R q := by
    dsimp only [qBar, restrictedSieveSubcone]
    rw [← Category.assoc, ← Category.assoc, joinMap_comp, joinMap_comp,
      Category.id_comp, sigmaMap_diagram_comp_orbitBranchesConeToTop]
  have hR : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{1}) ×ₘ
          ((discreteNerveIsoCoproduct (ULift.{1} (Branch p X))).hom ≫
            Limits.Sigma.map (fun c ↦ simplicialLeftConePoint.app (K c)))) ≫ qBar =
      orbitChartProductCone p X q := by
    dsimp only [qBar, orbitChartProductCone]
    rw [← Category.assoc, joinMap_comp, Category.id_comp,
      sigmaMap_point_comp_orbitBranchesConeToTop]
  rw [hL, hR] at hspan
  have hiso : IsCofinal (SSet.opFunctor.map (restrictedOverOpNerveIso p R).hom) :=
    isCofinal_of_isIso _
  exact (isLimitDiagram_restrict_iff_of_op_cofinal hiso (restrictedSieveSubcone p R q)).trans hspan

/-- **Restricted-sieve descent criterion.** Under the branch-limit hypothesis on `F`, a cone `q`
over all orbit probes into `X` is a limit diagram in `C` if and only if its restriction to the
eligible probes of `R` is a limit diagram in `C`. -/
theorem isLimitDiagram_restrictedSieveSubcone_iff_top {X : FiniteSite p} (R : Sieve X)
    {C : SSet.{1}} [C.Quasicategory]
    (F : SSet.uliftFunctor.{1, 0}.obj (nerve (WielandObj p)ᵒᵖ) ⟶ C)
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ C)
    (hF : simplicialLeftConeDiagram.app _ ≫ q =
      SSet.uliftFunctor.{1, 0}.map (nerveMap (restrictedOverProj (⊤ : Sieve X)).op) ≫ F)
    (hbranch : ∀ c : Branch p X, IsLimitDiagram (orbitBranchCone p R c F)) :
    IsLimitDiagram (restrictedSieveSubcone p R q) ↔ IsLimitDiagram q :=
  (isLimitDiagram_restrictedSieveSubcone_iff_product p R F q hF hbranch).trans
    (isLimitDiagram_topProbeCone_iff_product p X q).symm

/-- The strict loop-space diagram of HTT Warning 7.2.2.31 indexed directly on the lifted
opposite nerve `nerve (WielandObj p)ᵒᵖ`. -/
abbrev circleLoopOpNerveDiagram (K : CompactlyGeneratedWeakHausdorff.{0}) :
    SSet.uliftFunctor.{1, 0}.obj (nerve (WielandObj p)ᵒᵖ) ⟶ spaces.{0} :=
  strictKanDiagramNerve (circleLoopSingularPresheaf p (cgForgetToTop.obj K))
    (circleLoopSingularPresheaf_kan p (cgForgetToTop.obj K))

theorem orbitBranchCone_circleLoop_eq {X : FiniteSite p} (R : Sieve X) (c : Branch p X)
    (K : CompactlyGeneratedWeakHausdorff.{0}) :
    orbitBranchCone p R c (circleLoopOpNerveDiagram p K) =
      wielandLoopSieveCone (orbitChartSieve p R c) K := by
  unfold orbitBranchCone wielandLoopSieveCone strictKanCone uliftLeftConeIso
  rfl

/-- **Unconditional restricted-sieve descent for the actual loop-space diagram `F'`.**
For every finite continuous `ℤ_[p]`-action `X`, every covering sieve `R ∈ finiteTopology p X`,
every CGWH space `K`, and every cone `q` over `(restrictedOver ⊤)ᵒᵖ` with base `F' ∘ proj`,
restricting `q` to the eligible probes of `R` preserves and reflects the limit condition in
`spaces.{0}`. -/
theorem isLimitDiagram_restrictedSieveSubcone_circleLoop_iff_top {X : FiniteSite p} (R : Sieve X)
    (hR : R ∈ finiteTopology p X) (K : CompactlyGeneratedWeakHausdorff.{0})
    (q : simplicialLeftCone
        (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ spaces.{0})
    (hF : simplicialLeftConeDiagram.app _ ≫ q =
      SSet.uliftFunctor.{1, 0}.map (nerveMap (restrictedOverProj (⊤ : Sieve X)).op) ≫
        circleLoopOpNerveDiagram p K) :
    IsLimitDiagram (restrictedSieveSubcone p R q) ↔ IsLimitDiagram q := by
  apply isLimitDiagram_restrictedSieveSubcone_iff_top p R (circleLoopOpNerveDiagram p K) q hF
  intro c
  rw [orbitBranchCone_circleLoop_eq]
  exact wielandLoopSieveCone_isLimit (orbitChartSieve p R c)
    ((covering_iff_orbitChartSieves p R).1 hR c) K

/-- Unconditional product characterization of the restricted-sieve cone for `F'`. -/
theorem isLimitDiagram_restrictedSieveSubcone_circleLoop_iff_product {X : FiniteSite p}
    (R : Sieve X) (hR : R ∈ finiteTopology p X) (K : CompactlyGeneratedWeakHausdorff.{0})
    (q : simplicialLeftCone
        (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ spaces.{0})
    (hF : simplicialLeftConeDiagram.app _ ≫ q =
      SSet.uliftFunctor.{1, 0}.map (nerveMap (restrictedOverProj (⊤ : Sieve X)).op) ≫
        circleLoopOpNerveDiagram p K) :
    IsLimitDiagram (restrictedSieveSubcone p R q) ↔ IsProductDiagram (orbitChartProductCone p X q) :=
  (isLimitDiagram_restrictedSieveSubcone_circleLoop_iff_top p R hR K q hF).trans
    (isLimitDiagram_topProbeCone_iff_product p X q)

end WielandLimits

end
end HigherToposTheory.WielandProfiniteSite
