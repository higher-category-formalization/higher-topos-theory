module

public import HigherToposTheory.Chapter7.WielandFiniteOrbitCover
public import HigherToposTheory.Chapter7.WielandRestrictedSieveIndices
public import HigherToposTheory.Chapter7.WielandCoveringSieveLimits
import all HigherToposTheory.Chapter7.WielandSieveComponents

/-!
# Canonical orbit charts and slice splitting for restricted Wieland sieves

For the finite-site presentation of
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 2017, pp. 736–737), each orbit component `branchObj p X c` of a finite
continuous `ℤ_[p]`-action `X` is canonically isomorphic to the standard orbit
`(orbitInclusion p).obj ⟨finiteOrbitLevel p X c⟩` via the injective orbit
inclusion `finiteOrbitι p X c`.

This discharges the supplied-chart input of `WielandSieveComponents`, gives an
unconditional branch-by-branch covering criterion on `FiniteSite p`, identifies
the opposite probe index `(restrictedOver R)ᵒᵖ` strictly with the disjoint union
of the opposite standard sieve slices `(WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ`
over `(WielandObj p)ᵒᵖ`, and proves that at `R = ⊤` the discrete inclusion of the
canonical orbit charts has cofinal opposite nerve.
-/

@[expose] public section

open CategoryTheory Limits Function Opposite FintypeCatDiscrete SSet

namespace HigherToposTheory.WielandProfiniteSite.SieveComponents

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [hp : Fact p.Prime]

private theorem range_branchι (X : FiniteSite p) (c : Branch p X) :
    Set.range ((finitePoints p).map (branchι p X c)) = c.orbit := by
  let E := finiteSiteEquiv p
  let A := E.functor.obj X
  let B := orbitActionObj p A c
  let e := E.counitIso.app B
  let U := (Action.isContinuous FintypeCat.{0} (Multiplicative ℤ_[p])).ι ⋙
    forget (Action FintypeCat.{0} (Multiplicative ℤ_[p]))
  have hmap : (finitePoints p).map (branchι p X c) =
      U.map (e.hom ≫ orbitIncl p A c) := by
    change U.map (E.functor.map (branchι p X c)) = _
    rw [branchι, Functor.map_preimage]
    rfl
  have hb : Bijective (U.map e.hom) := (U.mapIso e).toEquiv.bijective
  rw [hmap]
  change Set.range ((Subtype.val : c.orbit → A.obj.V) ∘ U.map e.hom) = c.orbit
  rw [Set.range_comp, Set.range_eq_univ.mpr hb.surjective, Set.image_univ, Subtype.range_coe]

private theorem isIso_of_bijective_finitePoints {X Y : FiniteSite p} (f : X ⟶ Y)
    (hf : Bijective ((finitePoints p).map f)) : IsIso f := by
  let E := finiteSiteEquiv p
  let Ff := E.functor.map f
  let e : (E.functor.obj X).obj.V ≃ (E.functor.obj Y).obj.V := Equiv.ofBijective _ hf
  let invHom : E.functor.obj Y ⟶ E.functor.obj X :=
    ⟨{ hom := FintypeCat.homMk e.symm
       comm := fun g ↦ by
         ext y
         apply e.injective
         change e (e.symm ((E.functor.obj Y).obj.ρ g |>.asHom y)) =
           e ((E.functor.obj X).obj.ρ g |>.asHom (e.symm y))
         rw [e.apply_symm_apply]
         have hc := ConcreteCategory.congr_hom (Ff.hom.comm g) (e.symm y)
         change e ((E.functor.obj X).obj.ρ g |>.asHom (e.symm y)) =
           ((E.functor.obj Y).obj.ρ g).asHom (e (e.symm y)) at hc
         rw [hc, e.apply_symm_apply] }⟩
  have hFf : IsIso Ff := by
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · ext x
      exact e.symm_apply_apply x
    · ext y
      exact e.apply_symm_apply y
  exact isIso_of_reflects_iso f E.functor

theorem probeBranch_finiteOrbitι (X : FiniteSite p) (c : Branch p X) :
    probeBranch p (finiteOrbitι p X c) = c := by
  let _ : MulAction (Multiplicative ℤ_[p]) ((finitePoints p).obj X) :=
    inferInstanceAs (MulAction (Multiplicative ℤ_[p]) ((finiteSiteEquiv p).functor.obj X).obj.V)
  let U : WielandObj p := ⟨finiteOrbitLevel p X c⟩
  let z : (finitePoints p).obj ((orbitInclusion p).obj U) :=
    (orbitComparison p U).inv.hom.hom (0 : ZMod (p ^ U.level))
  let d : Branch p X := probeBranch p (finiteOrbitι p X c)
  have h1 : (finitePoints p).map (finiteOrbitι p X c) z ∈ c.orbit := by
    rw [← range_finiteOrbitι p X c]
    exact ⟨z, rfl⟩
  have h2 : (finitePoints p).map (finiteOrbitι p X c) z ∈ d.orbit := by
    rw [← range_branchι p X d, ← probeFactor_comp p (finiteOrbitι p X c), Functor.map_comp,
      types_comp_apply]
    exact ⟨(finitePoints p).map (probeFactor p (finiteOrbitι p X c)) z, rfl⟩
  exact (MulAction.orbitRel.Quotient.mem_orbit.mp h2).symm.trans
    (MulAction.orbitRel.Quotient.mem_orbit.mp h1)

/-- The canonical equivariant morphism from the standard orbit of `finiteOrbitLevel p X c`
onto the invariant orbit subaction `branchObj p X c`. -/
def branchChartHom (X : FiniteSite p) (c : Branch p X) :
    (orbitInclusion p).obj ⟨finiteOrbitLevel p X c⟩ ⟶ branchObj p X c :=
  probeFactor p (finiteOrbitι p X c) ≫
    eqToHom (congrArg (branchObj p X) (probeBranch_finiteOrbitι p X c))

@[reassoc] theorem branchChartHom_comp_branchι (X : FiniteSite p) (c : Branch p X) :
    branchChartHom p X c ≫ branchι p X c = finiteOrbitι p X c := by
  unfold branchChartHom
  have h : ∀ {d : Branch p X} (he : d = c),
      eqToHom (congrArg (branchObj p X) he) ≫ branchι p X c = branchι p X d := by
    rintro d rfl
    exact Category.id_comp _
  rw [Category.assoc, h (probeBranch_finiteOrbitι p X c), probeFactor_comp]

private theorem branchChartHom_bijective (X : FiniteSite p) (c : Branch p X) :
    Bijective ((finitePoints p).map (branchChartHom p X c)) := by
  constructor
  · intro x y hxy
    apply finiteOrbitι_injective p X c
    rw [← branchChartHom_comp_branchι p X c, Functor.map_comp, types_comp_apply,
      types_comp_apply, hxy]
  · intro y
    have hy : (finitePoints p).map (branchι p X c) y ∈
        Set.range ((finitePoints p).map (finiteOrbitι p X c)) := by
      rw [range_finiteOrbitι p X c, ← range_branchι p X c]
      exact ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    have hmono : Injective ((finitePoints p).map (branchι p X c)) :=
      (CategoryTheory.mono_iff_injective _).1 (inferInstance : Mono ((finitePoints p).map (branchι p X c)))
    apply hmono
    rw [← types_comp_apply, ← Functor.map_comp, branchChartHom_comp_branchι p X c]
    exact hz

instance (X : FiniteSite p) (c : Branch p X) : IsIso (branchChartHom p X c) :=
  isIso_of_bijective_finitePoints p (branchChartHom p X c) (branchChartHom_bijective p X c)

/-- The canonical orbit chart identifying the invariant orbit component `branchObj p X c`
with the standard orbit at `finiteOrbitLevel p X c`. -/
def branchChart (X : FiniteSite p) (c : Branch p X) :
    (orbitInclusion p).obj ⟨finiteOrbitLevel p X c⟩ ≅ branchObj p X c :=
  asIso (branchChartHom p X c)

@[reassoc] theorem branchChart_hom_comp_branchι (X : FiniteSite p) (c : Branch p X) :
    (branchChart p X c).hom ≫ branchι p X c = finiteOrbitι p X c :=
  branchChartHom_comp_branchι p X c

/-- The level of a standard orbit charting a branch is uniquely determined by the branch. -/
theorem branchChart_level_unique (X : FiniteSite p) (c : Branch p X) {U : WielandObj p}
    (e : (orbitInclusion p).obj U ≅ branchObj p X c) :
    U.level = finiteOrbitLevel p X c := by
  let iso : (orbitInclusion p).obj U ≅ (orbitInclusion p).obj ⟨finiteOrbitLevel p X c⟩ :=
    e ≪≫ (branchChart p X c).symm
  let f : U ⟶ ⟨finiteOrbitLevel p X c⟩ := (orbitInclusion p).preimage iso.hom
  let g : ⟨finiteOrbitLevel p X c⟩ ⟶ U := (orbitInclusion p).preimage iso.inv
  exact le_antisymm (le_of_hom g) (le_of_hom f)

/-! ### Unconditional standard orbit sieves and restricted-sieve splitting -/

/-- The sieve on the canonical standard orbit representing the `c`-branch of `R`. -/
abbrev orbitChartSieve {X : FiniteSite p} (R : Sieve X) (c : Branch p X) :
    Sieve (⟨finiteOrbitLevel p X c⟩ : WielandObj p) :=
  chartSieve p R c (branchChart p X c)

theorem mem_orbitChartSieve {X : FiniteSite p} (R : Sieve X) (c : Branch p X)
    {U : WielandObj p} (a : U ⟶ ⟨finiteOrbitLevel p X c⟩) :
    orbitChartSieve p R c a ↔ R ((orbitInclusion p).map a ≫ finiteOrbitι p X c) := by
  rw [mem_chartSieve, branchChart_hom_comp_branchι]

theorem orbitChartSieve_top (X : FiniteSite p) (c : Branch p X) :
    orbitChartSieve p (⊤ : Sieve X) c = ⊤ := by
  ext U a
  simp [mem_orbitChartSieve]

theorem orbitChartSieve_bot (X : FiniteSite p) (c : Branch p X) :
    orbitChartSieve p (⊥ : Sieve X) c = ⊥ := by
  ext U a
  simp [mem_orbitChartSieve]

theorem orbitChartSieve_mono {X : FiniteSite p} {R T : Sieve X} (h : R ≤ T) (c : Branch p X) :
    orbitChartSieve p R c ≤ orbitChartSieve p T c := by
  intro U a ha
  exact (mem_orbitChartSieve p T c a).2 (h _ ((mem_orbitChartSieve p R c a).1 ha))

/-- Unconditional covering criterion: a finite-site sieve covers exactly when each canonical
orbit chart sieve covers on the original orbit site. -/
theorem covering_iff_orbitChartSieves {X : FiniteSite p} (R : Sieve X) :
    R ∈ finiteTopology p X ↔
      ∀ c : Branch p X, orbitChartSieve p R c ∈ wielandTopology p ⟨finiteOrbitLevel p X c⟩ :=
  covering_iff_chartSieves p R (branchChart p X)

/-- Natural identification of each canonical chart sieve presheaf with the corresponding branch. -/
abbrev orbitChartSieveIso {X : FiniteSite p} (R : Sieve X) (c : Branch p X) :
    (orbitChartSieve p R c).functor ≅ branchPresheaf p R c :=
  chartSieveIso p R c (branchChart p X c)

/-- The disjoint sum of the canonical standard-orbit sieve presheaves over all branches of `X`. -/
abbrev orbitChartBranches {X : FiniteSite p} (R : Sieve X) : (WielandObj p)ᵒᵖ ⥤ Type :=
  sigmaPresheaf (fun c : Branch p X ↦ (orbitChartSieve p R c).functor)

/-- Natural isomorphism between pointwise disjoint sums induced by componentwise isomorphisms. -/
def sigmaPresheafIso {B : Type} [SmallCategory B] {A : Type}
    {P Q : A → (B ⥤ Type)} (e : ∀ a, P a ≅ Q a) :
    sigmaPresheaf P ≅ sigmaPresheaf Q :=
  NatIso.ofComponents
    (fun b ↦ Equiv.toIso
      { toFun := fun ⟨a, x⟩ ↦ ⟨a, (e a).hom.app b x⟩
        invFun := fun ⟨a, y⟩ ↦ ⟨a, (e a).inv.app b y⟩
        left_inv := fun ⟨a, x⟩ ↦ congrArg (Sigma.mk a)
          (ConcreteCategory.congr_hom ((e a).hom_inv_id_app b) x)
        right_inv := fun ⟨a, y⟩ ↦ congrArg (Sigma.mk a)
          (ConcreteCategory.congr_hom ((e a).inv_hom_id_app b) y) })
    (fun {b₁ b₂} f ↦ by
      apply ConcreteCategory.hom_ext
      rintro ⟨a, x⟩
      exact congrArg (Sigma.mk a) (ConcreteCategory.congr_hom ((e a).hom.naturality f) x))

/-- Unconditional splitting of `restrictedSieve p R` as the disjoint sum of the canonical
standard-orbit sieve presheaves. -/
def restrictedSieveOrbitIso {X : FiniteSite p} (R : Sieve X) :
    orbitChartBranches p R ≅ restrictedSieve p R :=
  sigmaPresheafIso (orbitChartSieveIso p R) ≪≫ restrictedSieveIso p R

theorem restrictedSieveOrbitIso_hom_apply {X : FiniteSite p} (R : Sieve X)
    (U : (WielandObj p)ᵒᵖ) (c : Branch p X) (a : (orbitChartSieve p R c).functor.obj U) :
    ((restrictedSieveOrbitIso p R).hom.app U ⟨c, a⟩).val =
      (orbitInclusion p).map a.val ≫ finiteOrbitι p X c := by
  change ((orbitChartSieveIso p R c).hom.app U a).val ≫ branchι p X c = _
  rw [chartSieveIso_hom_apply, Category.assoc, branchChart_hom_comp_branchι]

/-- Enlargement of the canonical orbit-chart branches along a sieve inclusion `R ≤ T`. -/
def orbitChartBranchesInclusion {X : FiniteSite p} {R T : Sieve X} (h : R ≤ T) :
    orbitChartBranches p R ⟶ orbitChartBranches p T where
  app _ := TypeCat.ofHom fun ⟨c, a⟩ ↦ ⟨c, ⟨a.val, orbitChartSieve_mono p h c _ a.property⟩⟩
  naturality _ _ _ := rfl

/-- The canonical orbit-chart splitting is natural with respect to sieve inclusions. -/
@[reassoc] theorem restrictedSieveOrbitIso_inclusion {X : FiniteSite p} {R T : Sieve X}
    (h : R ≤ T) :
    orbitChartBranchesInclusion p h ≫ (restrictedSieveOrbitIso p T).hom =
      (restrictedSieveOrbitIso p R).hom ≫ restrictedInclusion p h := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  rintro ⟨c, a⟩
  apply Subtype.ext
  exact (restrictedSieveOrbitIso_hom_apply p T U c _).trans
    (restrictedSieveOrbitIso_hom_apply p R U c a).symm

/-! ### Strict slice-index comparison over `(WielandObj p)ᵒᵖ` -/

section SliceIndex

variable {p}

/-- Convert elements of a standard orbit sieve into objects of the opposite `WielandSieveSlice`. -/
def sieveElementsToSliceOp {n : ℕ} (S : Sieve (⟨n⟩ : WielandObj p)) :
    S.functor.Elements ⥤ (WielandSieveSlice S)ᵒᵖ where
  obj e := op ⟨Over.mk e.val.val, e.val.property⟩
  map f := (ObjectProperty.homMk (Over.homMk f.hom.unop (congrArg Subtype.val f.map_val))).op

/-- Convert objects of the opposite `WielandSieveSlice` back into sieve elements. -/
def sliceOpToSieveElements {n : ℕ} (S : Sieve (⟨n⟩ : WielandObj p)) :
    (WielandSieveSlice S)ᵒᵖ ⥤ S.functor.Elements where
  obj a := S.functor.elementsMk (op a.unop.obj.left) ⟨a.unop.obj.hom, a.unop.property⟩
  map f := ⟨f.unop.hom.left.op, Subtype.ext (Over.w f.unop.hom)⟩

/-- Strict isomorphism identifying the category of elements of a standard orbit sieve with the
opposite of `WielandSieveSlice S`. -/
def sieveElementsSliceOpIso {n : ℕ} (S : Sieve (⟨n⟩ : WielandObj p)) :
    Cat.of S.functor.Elements ≅ Cat.of (WielandSieveSlice S)ᵒᵖ where
  hom := (sieveElementsToSliceOp S).toCatHom
  inv := (sliceOpToSieveElements S).toCatHom
  hom_inv_id := by
    change (sieveElementsToSliceOp S ⋙ sliceOpToSieveElements S).toCatHom = (𝟭 _).toCatHom
    apply congrArg Functor.toCatHom
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro A B f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  inv_hom_id := by
    change (sliceOpToSieveElements S ⋙ sieveElementsToSliceOp S).toCatHom = (𝟭 _).toCatHom
    apply congrArg Functor.toCatHom
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro A B f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

theorem sieveElementsSliceOpIso_comp_source {n : ℕ} (S : Sieve (⟨n⟩ : WielandObj p)) :
    (sieveElementsSliceOpIso S).hom.toFunctor ⋙ (wielandSieveSliceSource S).op =
      Functor.Elements.π S.functor := rfl

theorem sieveElementsSliceOpIso_inv_comp_π {n : ℕ} (S : Sieve (⟨n⟩ : WielandObj p)) :
    (sieveElementsSliceOpIso S).inv.toFunctor ⋙ Functor.Elements.π S.functor =
      (wielandSieveSliceSource S).op := rfl

/-- Inclusion of standard sieve slices induced by `S₁ ≤ S₂`. -/
abbrev sieveSliceIncl {n : ℕ} {S₁ S₂ : Sieve (⟨n⟩ : WielandObj p)} (h : S₁ ≤ S₂) :
    WielandSieveSlice S₁ ⥤ WielandSieveSlice S₂ :=
  ObjectProperty.ιOfLE (fun _ ha ↦ h _ ha)

/-- Inclusion of eligible probe categories induced by `R ≤ T`. -/
abbrev restrictedOverIncl {X : FiniteSite p} {R T : Sieve X} (h : R ≤ T) :
    restrictedOver R ⥤ restrictedOver T :=
  ObjectProperty.ιOfLE (fun _ ha ↦ h _ ha)

/-- Componentwise functor on a categorical disjoint union preserving the summand tag. -/
def sigmaFunctor {A : Type} {C D : A → Type} [∀ a, SmallCategory (C a)]
    [∀ a, SmallCategory (D a)] (F : ∀ a, C a ⥤ D a) :
    (Σ a : A, C a) ⥤ (Σ a : A, D a) :=
  CategoryTheory.Sigma.desc fun a ↦ F a ⋙ CategoryTheory.Sigma.incl a

/-- Componentwise isomorphism on a categorical disjoint union preserving the summand tag. -/
def sigmaCatIso {A : Type} {C D : A → Type} [∀ a, SmallCategory (C a)]
    [∀ a, SmallCategory (D a)] (e : ∀ a, Cat.of (C a) ≅ Cat.of (D a)) :
    Cat.of (Σ a : A, C a) ≅ Cat.of (Σ a : A, D a) where
  hom := (sigmaFunctor fun a ↦ (e a).hom.toFunctor).toCatHom
  inv := (sigmaFunctor fun a ↦ (e a).inv.toFunctor).toCatHom
  hom_inv_id := by
    change (sigmaFunctor (fun a ↦ (e a).hom.toFunctor) ⋙
      sigmaFunctor (fun a ↦ (e a).inv.toFunctor)).toCatHom = (𝟭 _).toCatHom
    apply congrArg Functor.toCatHom
    have hcomp : ∀ a, (e a).hom.toFunctor ⋙ (e a).inv.toFunctor = 𝟭 (C a) :=
      fun a ↦ congrArg Cat.Hom.toFunctor (e a).hom_inv_id
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨a, x⟩
      exact congrArg (Sigma.mk a) (Functor.congr_obj (hcomp a) x)
    · rintro X Y f
      change CategoryTheory.Sigma.SigmaHom (C := C) X Y at f
      cases f with
      | @mk a x y f =>
        have h : ∀ {F : C a ⥤ C a} (hF : F = 𝟭 (C a)),
            CategoryTheory.Sigma.SigmaHom.mk (F.map f) =
              eqToHom (congrArg (Sigma.mk a) (Functor.congr_obj hF x)) ≫
                CategoryTheory.Sigma.SigmaHom.mk f ≫
                eqToHom (congrArg (Sigma.mk a) (Functor.congr_obj hF y)).symm := by
          rintro F rfl
          simp
        exact h (hcomp a)
  inv_hom_id := by
    change (sigmaFunctor (fun a ↦ (e a).inv.toFunctor) ⋙
      sigmaFunctor (fun a ↦ (e a).hom.toFunctor)).toCatHom = (𝟭 _).toCatHom
    apply congrArg Functor.toCatHom
    have hcomp : ∀ a, (e a).inv.toFunctor ⋙ (e a).hom.toFunctor = 𝟭 (D a) :=
      fun a ↦ congrArg Cat.Hom.toFunctor (e a).inv_hom_id
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨a, x⟩
      exact congrArg (Sigma.mk a) (Functor.congr_obj (hcomp a) x)
    · rintro X Y f
      change CategoryTheory.Sigma.SigmaHom (C := D) X Y at f
      cases f with
      | @mk a x y f =>
        have h : ∀ {F : D a ⥤ D a} (hF : F = 𝟭 (D a)),
            CategoryTheory.Sigma.SigmaHom.mk (F.map f) =
              eqToHom (congrArg (Sigma.mk a) (Functor.congr_obj hF x)) ≫
                CategoryTheory.Sigma.SigmaHom.mk f ≫
                eqToHom (congrArg (Sigma.mk a) (Functor.congr_obj hF y)).symm := by
          rintro F rfl
          simp
        exact h (hcomp a)

/-- The componentwise slice inclusion on the disjoint union over orbit branches. -/
def orbitSliceSigmaIncl {X : FiniteSite p} {R T : Sieve X} (h : R ≤ T) :
    (Σ c : Branch p X, (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ) ⥤
      (Σ c : Branch p X, (WielandSieveSlice (orbitChartSieve p T c))ᵒᵖ) :=
  sigmaFunctor fun c ↦ (sieveSliceIncl (orbitChartSieve_mono p h c)).op

/-- The projection from the disjoint union of opposite standard sieve slices to `(WielandObj p)ᵒᵖ`. -/
abbrev orbitSliceSigmaProj {X : FiniteSite p} (R : Sieve X) :
    (Σ c : Branch p X, (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ) ⥤ (WielandObj p)ᵒᵖ :=
  CategoryTheory.Sigma.desc fun c ↦ (wielandSieveSliceSource (orbitChartSieve p R c)).op

/-- Strict isomorphism identifying the disjoint union of opposite standard orbit-chart sieve slices
with the opposite category `(restrictedOver R)ᵒᵖ` of eligible orbit probes. -/
def orbitSliceOverOpIso {X : FiniteSite p} (R : Sieve X) :
    Cat.of (Σ c : Branch p X, (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ) ≅
      Cat.of (restrictedOver R)ᵒᵖ :=
  sigmaCatIso (fun c ↦ (sieveElementsSliceOpIso (orbitChartSieve p R c)).symm) ≪≫
    sigmaElementsIso (fun c ↦ (orbitChartSieve p R c).functor) (restrictedSieve p R)
      (restrictedSieveOrbitIso p R) ≪≫
    elementsOverOpIso R

theorem orbitSliceOverOpIso_hom_obj {X : FiniteSite p} (R : Sieve X) (c : Branch p X)
    (a : (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ) :
    (orbitSliceOverOpIso R).hom.toFunctor.obj ⟨c, a⟩ =
      op ⟨CostructuredArrow.mk (S := orbitInclusion p)
        ((orbitInclusion p).map a.unop.obj.hom ≫ finiteOrbitι p X c),
        (mem_orbitChartSieve p R c a.unop.obj.hom).1 a.unop.property⟩ := by
  apply Opposite.unop_injective
  apply ObjectProperty.FullSubcategory.ext
  change CostructuredArrow.mk (S := orbitInclusion p)
      (((restrictedSieveOrbitIso p R).hom.app (op a.unop.obj.left)
        ⟨c, ⟨a.unop.obj.hom, a.unop.property⟩⟩).val) =
    CostructuredArrow.mk (S := orbitInclusion p)
      ((orbitInclusion p).map a.unop.obj.hom ≫ finiteOrbitι p X c)
  rw [restrictedSieveOrbitIso_hom_apply]

/-- The strict slice splitting commutes strictly with projections to `(WielandObj p)ᵒᵖ`. -/
theorem orbitSliceOverOpIso_comp_proj {X : FiniteSite p} (R : Sieve X) :
    (orbitSliceOverOpIso R).hom.toFunctor ⋙ (restrictedOverProj R).op =
      orbitSliceSigmaProj R := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨c, a⟩
    rfl
  · rintro ⟨c, a⟩ ⟨d, b⟩ f
    change CategoryTheory.Sigma.SigmaHom
      (C := fun c ↦ (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ) ⟨c, a⟩ ⟨d, b⟩ at f
    cases f with
    | mk f =>
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

/-- The strict slice splitting is natural with respect to sieve inclusions `R ≤ T`. -/
theorem orbitSliceOverOpIso_naturality {X : FiniteSite p} {R T : Sieve X} (h : R ≤ T) :
    orbitSliceSigmaIncl h ⋙ (orbitSliceOverOpIso T).hom.toFunctor =
      (orbitSliceOverOpIso R).hom.toFunctor ⋙ (restrictedOverIncl h).op := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨c, a⟩
    rfl
  · rintro X Y f
    change CategoryTheory.Sigma.SigmaHom
      (C := fun c ↦ (WielandSieveSlice (orbitChartSieve p R c))ᵒᵖ) X Y at f
    cases f with
    | @mk c a b f =>
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

/-- On nerves, the canonical orbit-chart splitting is a categorical equivalence strictly over
`nerve (WielandObj p)ᵒᵖ`. -/
theorem orbitSliceOverOp_nerve {X : FiniteSite p} (R : Sieve X) :
    SimplicialMap.IsCategoricalEquivalence (nerveMap (orbitSliceOverOpIso R).hom.toFunctor) ∧
    nerveMap (orbitSliceOverOpIso R).hom.toFunctor ≫ nerveMap (restrictedOverProj R).op =
      nerveMap (orbitSliceSigmaProj R) := by
  have : IsIso (nerveMap (orbitSliceOverOpIso R).hom.toFunctor) :=
    (nerveFunctor.mapIso (orbitSliceOverOpIso R)).isIso_hom
  refine ⟨SimplicialMap.IsCategoricalEquivalence.of_isIso _, ?_⟩
  change nerveMap ((orbitSliceOverOpIso R).hom.toFunctor ⋙ (restrictedOverProj R).op) = _
  rw [orbitSliceOverOpIso_comp_proj]

/-! ### Discrete inclusion of canonical orbit charts at `R = ⊤` -/

/-- The discrete inclusion sending each orbit branch `c` to its canonical orbit chart
`finiteOrbitι p X c` inside `(restrictedOver ⊤)ᵒᵖ`. -/
def orbitChartTopInclusion (p : ℕ) [Fact p.Prime] (X : FiniteSite p) :
    Discrete (Branch p X) ⥤ (restrictedOver (⊤ : Sieve X))ᵒᵖ :=
  Discrete.functor fun c ↦ op ⟨CostructuredArrow.mk (S := orbitInclusion p) (finiteOrbitι p X c), trivial⟩

/-- The canonical initial vertex of the top chart slice on branch `c`. -/
def orbitChartTopObj (p : ℕ) [Fact p.Prime] (X : FiniteSite p) (c : Branch p X) :
    (WielandSieveSlice (orbitChartSieve p (⊤ : Sieve X) c))ᵒᵖ :=
  op ⟨Over.mk (𝟙 (⟨finiteOrbitLevel p X c⟩ : WielandObj p)),
    (mem_orbitChartSieve p (⊤ : Sieve X) c _).2 trivial⟩

theorem orbitSliceOverOpIso_top_obj (p : ℕ) [Fact p.Prime] (X : FiniteSite p) (c : Branch p X) :
    (orbitSliceOverOpIso (⊤ : Sieve X)).hom.toFunctor.obj ⟨c, orbitChartTopObj p X c⟩ =
      (orbitChartTopInclusion p X).obj ⟨c⟩ := by
  rw [orbitSliceOverOpIso_hom_obj]
  apply Opposite.unop_injective
  apply ObjectProperty.FullSubcategory.ext
  change CostructuredArrow.mk (S := orbitInclusion p)
      ((orbitInclusion p).map (𝟙 _) ≫ finiteOrbitι p X c) =
    CostructuredArrow.mk (S := orbitInclusion p) (finiteOrbitι p X c)
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem probeBranch_comp_finiteOrbitι (p : ℕ) [Fact p.Prime] (X : FiniteSite p)
    (c' : Branch p X) {U : WielandObj p} (g' : U ⟶ ⟨finiteOrbitLevel p X c'⟩) :
    probeBranch p ((orbitInclusion p).map g' ≫ finiteOrbitι p X c') = c' := by
  have hbi := branch_postcomp_bijective p X U
  let k : (orbitInclusion p).obj U ⟶ branchObj p X c' :=
    (orbitInclusion p).map g' ≫ (branchChart p X c').hom
  have hk : k ≫ branchι p X c' = (orbitInclusion p).map g' ≫ finiteOrbitι p X c' := by
    dsimp only [k]
    rw [Category.assoc, branchChart_hom_comp_branchι]
  have hpair : (⟨c', k⟩ : Σ d : Branch p X, (orbitInclusion p).obj U ⟶ branchObj p X d) =
      ⟨probeBranch p (k ≫ branchι p X c'), probeFactor p (k ≫ branchι p X c')⟩ :=
    hbi.injective (probeFactor_comp p (k ≫ branchι p X c')).symm
  rw [← hk]
  exact (congrArg Sigma.fst hpair).symm

private theorem eq_of_same_branch_factor (p : ℕ) [Fact p.Prime] {X : FiniteSite p}
    {d : (restrictedOver (⊤ : Sieve X))ᵒᵖᵒᵖ}
    {c c' : Branch p X} (hcc : c' = c)
    (φ : d.unop.unop ⟶ ⟨CostructuredArrow.mk (S := orbitInclusion p) (finiteOrbitι p X c), trivial⟩)
    (ψ : d.unop.unop ⟶ ⟨CostructuredArrow.mk (S := orbitInclusion p) (finiteOrbitι p X c'), trivial⟩) :
    φ.op.op ≫ (orbitChartTopInclusion p X).op.map
      (eqToHom (congrArg (fun b ↦ op (Discrete.mk b)) hcc.symm)) = ψ.op.op := by
  subst hcc
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  change φ.op.op ≫ 𝟙 _ = ψ.op.op
  rw [Category.comp_id]
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  apply (orbitInclusion p).map_injective
  apply (cancel_mono (finiteOrbitι p X c')).1
  exact (CostructuredArrow.w φ.hom).trans (CostructuredArrow.w ψ.hom).symm

private theorem orbitChartTopInclusion_op_structuredArrow_isInitial
    (p : ℕ) [Fact p.Prime] (X : FiniteSite p)
    (d : (restrictedOver (⊤ : Sieve X))ᵒᵖᵒᵖ) :
    ∃ s : StructuredArrow d (orbitChartTopInclusion p X).op, Nonempty (IsInitial s) := by
  let a : restrictedOver (⊤ : Sieve X) := d.unop.unop
  let f : (orbitInclusion p).obj a.obj.left ⟶ X := a.obj.hom
  let c : Branch p X := probeBranch p f
  let g : a.obj.left ⟶ ⟨finiteOrbitLevel p X c⟩ :=
    (orbitInclusion p).preimage (probeFactor p f ≫ (branchChart p X c).inv)
  have hg : (orbitInclusion p).map g ≫ finiteOrbitι p X c = f := by
    rw [show (orbitInclusion p).map g = probeFactor p f ≫ (branchChart p X c).inv from
      (orbitInclusion p).map_preimage _]
    rw [Category.assoc, ← branchChart_hom_comp_branchι p X c, Iso.inv_hom_id_assoc,
      probeFactor_comp]
  let φ : a ⟶ ⟨CostructuredArrow.mk (S := orbitInclusion p) (finiteOrbitι p X c), trivial⟩ :=
    ObjectProperty.homMk (CostructuredArrow.homMk g hg)
  let s : StructuredArrow d (orbitChartTopInclusion p X).op :=
    StructuredArrow.mk (Y := op (Discrete.mk c)) φ.op.op
  refine ⟨s, ⟨IsInitial.ofUniqueHom (fun t ↦ ?_) (fun t u ↦ ?_)⟩⟩
  · let c' : Branch p X := t.right.unop.as
    let g' : a.obj.left ⟶ ⟨finiteOrbitLevel p X c'⟩ := t.hom.unop.unop.hom.left
    have hg' : (orbitInclusion p).map g' ≫ finiteOrbitι p X c' = f :=
      CostructuredArrow.w t.hom.unop.unop.hom
    have hcc : c' = c :=
      (probeBranch_comp_finiteOrbitι p X c' g').symm.trans (congrArg (probeBranch p) hg')
    have hright : s.right = t.right := congrArg (fun b ↦ op (Discrete.mk b)) hcc.symm
    refine StructuredArrow.homMk (eqToHom hright) ?_
    exact eq_of_same_branch_factor p hcc φ t.hom.unop.unop
  · apply StructuredArrow.hom_ext
    exact Subsingleton.elim _ _

/-- The opposite nerve of the discrete orbit-chart inclusion into `(restrictedOver ⊤)ᵒᵖ`
is cofinal, so limit cones over all probes into `X` are detected by their restrictions to
the canonical orbit charts. -/
theorem orbitChartTopInclusion_op_cofinal (p : ℕ) [Fact p.Prime] (X : FiniteSite p) :
    IsCofinal (SSet.opFunctor.map (nerveMap (orbitChartTopInclusion p X))) := by
  let A := Discrete (Branch p X)
  let B := (restrictedOver (⊤ : Sieve X))ᵒᵖ
  let F : A ⥤ B := orbitChartTopInclusion p X
  have hFop : IsCofinal (nerveMap F.op) := by
    rw [isCofinal_nerveMap_iff]
    intro d
    obtain ⟨s, ⟨hs⟩⟩ := orbitChartTopInclusion_op_structuredArrow_isInitial p X d
    exact isWeaklyContractible_nerve_of_isInitial hs
  let eA := nerveOpIso A
  let eB := nerveOpIso B
  have hsq : SSet.opFunctor.map (nerveMap F) = eA.inv ≫ nerveMap F.op ≫ eB.hom := by
    apply (cancel_mono eB.inv).1
    rw [Category.assoc, Category.assoc, eB.hom_inv_id, Category.comp_id]
    have h := (nerveMap_op_comp_nerveOpIso_hom F).symm
    have h' := congrArg (fun k ↦ eA.inv ≫ k ≫ eB.inv) h
    dsimp only [eA, eB] at h' ⊢
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h'
  rw [hsq]
  exact (isCofinal_of_isIso eA.inv).comp (hFop.comp (isCofinal_of_isIso eB.hom))

end SliceIndex

end
end SieveComponents
end HigherToposTheory.WielandProfiniteSite
