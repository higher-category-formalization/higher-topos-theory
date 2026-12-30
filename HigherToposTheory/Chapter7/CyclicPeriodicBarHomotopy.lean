module

public import HigherToposTheory.Chapter7.BarCohomologyInflation
public import HigherToposTheory.Chapter7.CyclicPeriodicRefinement

/-!
# Comparing the actual periodic and bar cyclic quotient maps

Restriction of a projective resolution along a group quotient preserves
exactness, but its terms need not be projective. Two augmentation-compatible
maps from a projective chain complex to such an exact target are homotopic.
Applied to the actual bar and periodic quotient maps, this gives the required
homotopy comparison for the cyclic inflation calculation in HTT Warning
7.2.2.31 (April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Rep HomologicalComplex

universe u v

namespace HigherToposTheory.CyclicPeriodicBarHomotopy

section ExactTarget

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {P Q : ChainComplex C ℕ} [∀ i, Projective (P.X i)]

/- The following generalization adapts the homotopy construction in Mathlib's
`CategoryTheory.ProjectiveResolution.liftHomotopyZero`, pinned source:
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Projective/Resolution.lean.
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Kim Morrison, Jakob von Raumer, Joël Riou.
-/

/-- A map out of a projective chain complex into an augmented exact chain complex
which vanishes under the augmentation is homotopic to zero. The target need
only be exact at positive degrees and at its augmentation. -/
def homotopyZeroOfAugmentedExact {Z : C} (ε : Q.X 0 ⟶ Z)
    (hε : Q.d 1 0 ≫ ε = 0) (h0 : (ShortComplex.mk _ _ hε).Exact)
    (hpos : ∀ n : ℕ, (ShortComplex.mk _ _ (Q.d_comp_d (n + 2) (n + 1) n)).Exact)
    (f : P ⟶ Q) (hf : f.f 0 ≫ ε = 0) : Homotopy f 0 := by
  let u₀ := h0.liftFromProjective (f.f 0) hf
  have hu₀ : u₀ ≫ Q.d 1 0 = f.f 0 := h0.liftFromProjective_comp _ _
  have h₁ : (f.f 1 - P.d 1 0 ≫ u₀) ≫ Q.d 1 0 = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, f.comm 1 0, hu₀, sub_self]
  let u₁ := (hpos 0).liftFromProjective (f.f 1 - P.d 1 0 ≫ u₀) h₁
  have hu₁ : u₁ ≫ Q.d 2 1 = f.f 1 - P.d 1 0 ≫ u₀ := (hpos 0).liftFromProjective_comp _ _
  have hcomm : f.f 1 = P.d 1 0 ≫ u₀ + u₁ ≫ Q.d 2 1 := by rw [hu₁]; abel
  refine Homotopy.mkInductive f u₀ hu₀.symm u₁ hcomm ?_
  rintro n ⟨a, b, hab⟩
  have hc : (f.f (n + 2) - P.d (n + 2) (n + 1) ≫ b) ≫ Q.d (n + 2) (n + 1) = 0 := by
    simp [hab]
  let c := (hpos (n + 1)).liftFromProjective
    (f.f (n + 2) - P.d (n + 2) (n + 1) ≫ b) hc
  have hc' : c ≫ Q.d (n + 3) (n + 2) = f.f (n + 2) - P.d (n + 2) (n + 1) ≫ b :=
    (hpos (n + 1)).liftFromProjective_comp _ _
  refine ⟨c, ?_⟩
  rw [hc']
  abel

/-- Two maps from a projective chain complex into an augmented exact complex
are homotopic if their degree-zero augmentations agree. -/
def homotopyOfAugmentedExact {Z : C} (ε : Q.X 0 ⟶ Z)
    (hε : Q.d 1 0 ≫ ε = 0) (h0 : (ShortComplex.mk _ _ hε).Exact)
    (hpos : ∀ n : ℕ, (ShortComplex.mk _ _ (Q.d_comp_d (n + 2) (n + 1) n)).Exact)
    (f g : P ⟶ Q) (hfg : f.f 0 ≫ ε = g.f 0 ≫ ε) : Homotopy f g :=
  Homotopy.equivSubZero.invFun
    (homotopyZeroOfAugmentedExact ε hε h0 hpos (f - g) (by simp [hfg]))

end ExactTarget

section Pullback

open HigherToposTheory.BarCohomologyInflation

variable {R G H : Type u} [CommRing R] [Group G] [Group H]
variable {P : ChainComplex (Rep R G) ℕ} {Q : ChainComplex (Rep R H) ℕ}
variable {A : Rep R H} {B : Rep R G}

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of linear-Yoneda cochains carries a homotopy of chain maps into
a homotopy of the induced cochain maps. -/
def pullbackHomCochainsHomotopy (q : G →* H)
    {s t : P ⟶ ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q}
    (θ : Homotopy s t) (f : Rep.res q A ⟶ B) :
    Homotopy (pullbackHomCochains q s f) (pullbackHomCochains q t f) where
  hom i j := ModuleCat.ofHom {
    toFun σ := θ.hom j i ≫ (Rep.resFunctor q).map σ ≫ f
    map_add' σ τ := by
      change θ.hom j i ≫ (Rep.resFunctor q).map (σ + τ) ≫ f = _
      rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    map_smul' r σ := by
      change θ.hom j i ≫ (Rep.resFunctor q).map (r • σ) ≫ f = _
      rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
      rfl }
  zero i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    change θ.hom j i ≫ (Rep.resFunctor q).map σ ≫ f = 0
    rw [θ.zero j i hij, zero_comp]
  comm i := by
    rw [Homotopy.dNext_cochainComplex, prevD_nat,
      ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    change Q.X i ⟶ A at σ
    change s.f i ≫ (Rep.resFunctor q).map σ ≫ f =
      θ.hom i (i + 1) ≫ (Rep.resFunctor q).map (Q.d (i + 1) i ≫ σ) ≫ f +
      P.d i (i - 1) ≫ (θ.hom (i - 1) i ≫ (Rep.resFunctor q).map σ ≫ f) +
      t.f i ≫ (Rep.resFunctor q).map σ ≫ f
    have h := θ.comm i
    rw [dNext_nat, Homotopy.prevD_chainComplex] at h
    rw [h]
    change ((P.d i (i - 1) ≫ θ.hom (i - 1) i +
      θ.hom i (i + 1) ≫
        (((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q).d (i + 1) i +
      t.f i) ≫ (Rep.resFunctor q).map σ ≫ f) = _
    rw [Functor.map_comp]
    simp only [Functor.mapHomologicalComplex_obj_d]
    simp only [Preadditive.add_comp, Category.assoc]
    abel

/-- Precomposition on the actual linear-Yoneda cochain complexes over one group. -/
abbrev precomposeHomCochains {P Q : ChainComplex (Rep R G) ℕ} (s : P ⟶ Q)
    (A : Rep R G) : Q.linearYonedaObj R A ⟶ P.linearYonedaObj R A :=
  pullbackHomCochains (MonoidHom.id G) s (𝟙 A)

set_option backward.isDefEq.respectTransparency false in
theorem pullbackHomCochains_precompose (q : G →* H)
    {L : ChainComplex (Rep R G) ℕ} (u : L ⟶ P)
    (s : P ⟶ ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q)
    (f : Rep.res q A ⟶ B) :
    pullbackHomCochains q (u ≫ s) f =
      pullbackHomCochains q s f ≫ precomposeHomCochains u B := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro σ
  change (u.f i ≫ s.f i) ≫ (Rep.resFunctor q).map σ ≫ f =
    u.f i ≫ (s.f i ≫ (Rep.resFunctor q).map σ ≫ f) ≫ 𝟙 B
  simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem pullbackHomCochains_postcompose (q : G →* H)
    {L : ChainComplex (Rep R H) ℕ}
    (s : P ⟶ ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q)
    (v : Q ⟶ L) (f : Rep.res q A ⟶ B) :
    pullbackHomCochains q
        (s ≫ ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).map v) f =
      precomposeHomCochains v A ≫ pullbackHomCochains q s f := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro σ
  change (s.f i ≫ (Rep.resFunctor q).map (v.f i)) ≫ (Rep.resFunctor q).map σ ≫ f =
    s.f i ≫ (Rep.resFunctor q).map (v.f i ≫ σ ≫ 𝟙 A) ≫ f
  rw [Category.comp_id, (Rep.resFunctor q).map_comp]
  simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem precomposeHomCochains_id (P : ChainComplex (Rep R G) ℕ) (B : Rep R G) :
    precomposeHomCochains (𝟙 P) B = 𝟙 (P.linearYonedaObj R B) := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro σ
  change (𝟙 (P.X i)) ≫ σ ≫ 𝟙 B = σ
  simp

/-- A homotopy equivalence of chain complexes induces a contravariant homotopy
equivalence of the actual linear-Yoneda cochain complexes. -/
def precomposeHomotopyEquiv {P Q : ChainComplex (Rep R G) ℕ} (e : HomotopyEquiv P Q)
    (B : Rep R G) : HomotopyEquiv (Q.linearYonedaObj R B) (P.linearYonedaObj R B) where
  hom := precomposeHomCochains e.hom B
  inv := precomposeHomCochains e.inv B
  homotopyHomInvId := by
    rw [← pullbackHomCochains_precompose (MonoidHom.id G) e.inv e.hom (𝟙 B),
      ← precomposeHomCochains_id Q B]
    exact pullbackHomCochainsHomotopy (MonoidHom.id G) e.homotopyInvHomId (𝟙 B)
  homotopyInvHomId := by
    rw [← pullbackHomCochains_precompose (MonoidHom.id G) e.hom e.inv (𝟙 B),
      ← precomposeHomCochains_id P B]
    exact pullbackHomCochainsHomotopy (MonoidHom.id G) e.homotopyHomInvId (𝟙 B)

end Pullback

section Cyclic

variable {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]

/-- Restriction of an actual projective resolution along a group homomorphism is
exact as an augmented chain complex, whether or not restriction preserves projectives.
This compares any two augmentation-compatible maps out of a projective source. -/
def homotopyIntoRestrictedResolution (q : G →* H) {P : ChainComplex (Rep R G) ℕ}
    [∀ i, Projective (P.X i)] {Z : Rep R H} (Q : ProjectiveResolution Z)
    (f g : P ⟶ ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex)
    (hfg : f.f 0 ≫ (Rep.resFunctor q).map (Q.π.f 0) =
      g.f 0 ≫ (Rep.resFunctor q).map (Q.π.f 0)) : Homotopy f g := by
  refine homotopyOfAugmentedExact ((Rep.resFunctor q).map (Q.π.f 0)) ?_ ?_ ?_ f g hfg
  · change (Rep.resFunctor q).map (Q.complex.d 1 0) ≫ (Rep.resFunctor q).map (Q.π.f 0) = 0
    rw [← Functor.map_comp, Q.complex_d_comp_π_f_zero, Functor.map_zero]
  · exact Q.exact₀.map (Rep.resFunctor q)
  · intro n
    exact (Q.exact_succ n).map (Rep.resFunctor q)

open HigherToposTheory.CyclicPeriodicRefinement HigherToposTheory.BarCohomologyInflation

/-- The actual periodic-to-bar homotopy equivalence for the same cyclic group and
its trivial representation. -/
abbrev periodicToBar (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :=
  ProjectiveResolution.homotopyEquiv (Rep.FiniteCyclicGroup.resolution R g hg) (Rep.barResolution R G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The actual periodic quotient refinement and the actual bar quotient refinement
agree up to chain homotopy after comparison of the native resolutions. -/
def periodicBarQuotientHomotopy (q : G →* H) (hq : Function.Surjective q) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Homotopy ((periodicToBar (R := R) g hg).hom ≫ barQuotientMap q)
      (periodicQuotientMap q hq g hg ≫
        ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (periodicToBar (R := R) (q g) (generator_image_of_surjective q hq g hg)).hom) := by
  let P := Rep.FiniteCyclicGroup.resolution R g hg
  let Q := Rep.FiniteCyclicGroup.resolution R (q g) (generator_image_of_surjective q hq g hg)
  let U := Rep.barResolution R G
  let V := Rep.barResolution R H
  have hG := congrArg (fun f => f.f 0) (ProjectiveResolution.homotopyEquiv_hom_π P U)
  have hH := congrArg (fun f => f.f 0) (ProjectiveResolution.homotopyEquiv_hom_π Q V)
  change (periodicToBar (R := R) g hg).hom.f 0 ≫ U.π.f 0 = P.π.f 0 at hG
  change (periodicToBar (R := R) (q g) (generator_image_of_surjective q hq g hg)).hom.f 0 ≫
    V.π.f 0 = Q.π.f 0 at hH
  apply homotopyIntoRestrictedResolution q V
  change ((periodicToBar (R := R) g hg).hom.f 0 ≫ (barQuotientMap q).f 0) ≫
      (Rep.resFunctor q).map (V.π.f 0) =
    ((periodicQuotientMap q hq g hg).f 0 ≫ (Rep.resFunctor q).map
        ((periodicToBar (R := R) (q g) (generator_image_of_surjective q hq g hg)).hom.f 0)) ≫
      (Rep.resFunctor q).map (V.π.f 0)
  have hbar := barQuotientMap_augmentation (R := R) q
  have hperiodic := periodicQuotientMap_augmentation (R := R) q hq g hg
  change (barQuotientMap (R := R) q).f 0 ≫ (Rep.resFunctor q).map (V.π.f 0) = U.π.f 0 at hbar
  change (periodicQuotientMap (R := R) q hq g hg).f 0 ≫
    (Rep.resFunctor q).map (Q.π.f 0) = P.π.f 0 at hperiodic
  calc
    _ = _ ≫ U.π.f 0 := by rw [Category.assoc, hbar]
    _ = P.π.f 0 := hG
    _ = _ := by rw [Category.assoc, ← Functor.map_comp, hH, hperiodic]

/-- The native ordinary group cohomology isomorphism to the homology of the
periodic linear-Yoneda cochain complex. -/
def periodicHomologyIso (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (A : Rep R G) (n : ℕ) :
    groupCohomology A n ≅ ((Rep.FiniteCyclicGroup.resolution R g hg).complex.linearYonedaObj R A).homology n :=
  HomologicalComplex.homologyMapIso (groupCohomology.inhomogeneousCochainsIso A) n ≪≫
    (precomposeHomotopyEquiv (periodicToBar g hg) A).toHomologyIso n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- In every degree, actual ordinary group cohomology inflation with a coefficient
map is identified with the map of periodic-resolution cochain homology induced by
the explicit cyclic quotient chain map. -/
theorem periodicHomologyIso_natural (q : G →* H) (hq : Function.Surjective q)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) {A : Rep R H} {B : Rep R G}
    (f : Rep.res q A ⟶ B) (n : ℕ) :
    groupCohomology.map q f n ≫ (periodicHomologyIso g hg B n).hom =
      (periodicHomologyIso (q g) (generator_image_of_surjective q hq g hg) A n).hom ≫
        homologyMap (pullbackHomCochains q (periodicQuotientMap q hq g hg) f) n := by
  let u : (Rep.FiniteCyclicGroup.resolution R g hg).complex ⟶ Rep.barComplex R G :=
    (periodicToBar (R := R) g hg).hom
  let v : (Rep.FiniteCyclicGroup.resolution R (q g)
      (generator_image_of_surjective q hq g hg)).complex ⟶ Rep.barComplex R H :=
    (periodicToBar (R := R) (q g) (generator_image_of_surjective q hq g hg)).hom
  let F := homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n
  have h := (pullbackHomCochainsHomotopy q (periodicBarQuotientHomotopy (R := R) q hq g hg) f).homologyMap_eq n
  change F.map (pullbackHomCochains q (u ≫ barQuotientMap q) f) =
    F.map (pullbackHomCochains q (periodicQuotientMap q hq g hg ≫
      ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).map v) f) at h
  rw [pullbackHomCochains_precompose, pullbackHomCochains_postcompose,
    Functor.map_comp, Functor.map_comp] at h
  change groupCohomology.map q f n ≫
      (homologyMapIso (groupCohomology.inhomogeneousCochainsIso B) n).hom ≫
        F.map (precomposeHomCochains u B) =
    ((homologyMapIso (groupCohomology.inhomogeneousCochainsIso A) n).hom ≫
        F.map (precomposeHomCochains v A)) ≫
      F.map (pullbackHomCochains q (periodicQuotientMap q hq g hg) f)
  rw [← Category.assoc, barHomologyIso_natural, Category.assoc]
  change (homologyMapIso (groupCohomology.inhomogeneousCochainsIso A) n).hom ≫
      (F.map (pullbackHomCochains q (barQuotientMap q) f) ≫ F.map (precomposeHomCochains u B)) = _
  rw [h, Category.assoc]

end Cyclic

end HigherToposTheory.CyclicPeriodicBarHomotopy
