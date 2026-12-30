module

public import HigherToposTheory.Chapter2.CartesianInitialObjects
public import HigherToposTheory.Chapter2.CartesianOvercategories
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.JoyalFibrancy
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter2.StrongInitiality
public import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Relative colimits, Cartesian fibrations, and base change

HTT Lemma 4.3.1.13, Proposition 4.3.1.14, Corollary 4.3.1.15, and Corollary 4.3.1.16
(April 9, 2017, printed pp. 268–271,
[PDF pp. 286–289](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=286)).

## Relative colimits and relative initiality

Following HTT Definition 4.3.1.1 (printed p. 261, PDF p. 279):
- `IsRelativeColimit p f`: for `p : C ⟶ D` and `f : K ⋆ Δ[0] ⟶ C`, the relative undercategory
  comparison `C_{f/} ⟶ C_{f₀/} ×_{D_{(f₀ ≫ p)/}} D_{(f ≫ p)/}` (where `f₀ = inl ≫ f`) is a
  trivial Kan fibration.
- `IsRelativeInitial p c`: the `K = ∅` case for a vertex `c : C _⦋0⦌`, asking that the
  comparison `C_{c/} ⟶ C ×_D D_{p(c)/}` be a trivial Kan fibration.

## Main results

- **Lemma 4.3.1.13** (`isRelativeInitial_iff_isInitial_pullback_undercategory` and
  `isRelativeInitial_iff_isHInitial_pullback_undercategory`): for an inner fibration
  `p : C ⟶ D` of ∞-categories and `c : C _⦋0⦌` with `d = p(c)`, `c` is `p`-initial in `C` if
  and only if `(c, id_d)` is initial in `C ×_D D_{d/}`.
- **Proposition 4.3.1.14** (`isRelativeInitial_of_fiber_isRelativeInitial`): given a
  commutative triangle `p ≫ r = q` of ∞-categories where `p` and `r` are inner fibrations, `q`
  is a Cartesian fibration, and `p` carries `q`-Cartesian edges to `r`-Cartesian edges, a vertex
  `c` of `C` over `e = q(c)` that is `p_e`-initial in the fiber `C_e` is `p`-initial in `C`.
- **Corollary 4.3.1.15** (`isRelativeColimit_pullback_iff`): if in addition `r` is a Cartesian
  fibration and `s : E' ⟶ E` is any functor of ∞-categories, then a diagram `f' : K ⋆ Δ[0] ⟶ C'`
  into `C' = C ×_E E'` is a `p'`-colimit diagram if and only if `f' ≫ fst` is a `p`-colimit
  diagram in `C`.
- **Corollary 4.3.1.16** (`isColimitDiagram_fiber_iff_isRelativeColimit`): for a Cartesian
  fibration `p : C ⟶ E` of ∞-categories and `e : E _⦋0⦌`, a diagram `f : K ⋆ Δ[0] ⟶ C_e` into
  the fiber over `e` is a colimit diagram in `C_e` if and only if its image in `C` is a
  `p`-colimit diagram.

Along the way we prove that for any Cartesian fibration `q : C ⟶ E` and diagram `f₀ : K ⟶ C`,
the induced functor `C_{f₀/} ⟶ E_{(f₀ ≫ q)/}` is a Cartesian fibration whose Cartesian edges
are precisely those projecting to `q`-Cartesian edges in `C`
(`isCartesianFibration_simplicialUndercategoryPostcomp`,
`isCartesianEdge_simplicialUndercategoryPostcomp_iff`), using HTT Proposition 3.1.1.11
(`MarkedSSet.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev pt {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X :=
  SSet.const x

private theorem innerFibration_of_isPullback {X' X S' S : SSet.{u}}
    {fst : X' ⟶ X} {snd : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (pb : IsPullback fst snd p g) (hp : InnerFibration p) : InnerFibration snd :=
  (SSet.innerFibration_iff snd).2
    (SSet.innerFibrations.of_isPullback pb ((SSet.innerFibration_iff p).1 hp))

private theorem innerFibration_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [InnerFibration f] [InnerFibration g] : InnerFibration (f ≫ g) :=
  (SSet.innerFibration_iff (f ≫ g)).2
    (SSet.innerFibrations.comp_mem f g ((SSet.innerFibration_iff f).1 inferInstance)
      ((SSet.innerFibration_iff g).1 inferInstance))

private def pullbackMapIso {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.{u}}
    (f₁ : X₁ ⟶ Z₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Z₂) (g₂ : Y₂ ⟶ Z₂)
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (hf : f₁ ≫ eZ.hom = eX.hom ≫ f₂) (hg : g₁ ≫ eZ.hom = eY.hom ≫ g₂) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.map f₁ g₁ f₂ g₂ eX.hom eY.hom eZ.hom hf hg
  inv := pullback.map f₂ g₂ f₁ g₁ eX.inv eY.inv eZ.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hf])
    (by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hg])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · simp

private theorem simplicialUndercategoryHomEquiv_change_id {A B X S : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ S} (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r) :
    (simplicialUndercategoryHomEquiv r (simplicialUndercategory p)
      (simplicialUndercategoryChange p i q h)).val =
    simplicialJoinBifunctor.map (i ×ₘ 𝟙 _) ≫
      (simplicialUndercategoryHomEquiv p _ (𝟙 _)).val ≫ q := by
  simpa only [Category.id_comp] using simplicialUndercategoryHomEquiv_change p i q h (𝟙 _)

private theorem undercategoryChange_comp {A B C' X Y Z : SSet.{u}}
    (p : C' ⟶ X) {r : B ⟶ Y} {s : A ⟶ Z}
    (i : B ⟶ C') (q : X ⟶ Y) (h₁ : i ≫ p ≫ q = r)
    (j : A ⟶ B) (t : Y ⟶ Z) (h₂ : j ≫ r ≫ t = s) :
    simplicialUndercategoryChange p i q h₁ ≫ simplicialUndercategoryChange r j t h₂ =
      simplicialUndercategoryChange p (j ≫ i) (q ≫ t)
        (by rw [Category.assoc, ← Category.assoc i, ← Category.assoc (i ≫ p),
          Category.assoc i, h₁, h₂]) := by
  apply (simplicialUndercategoryHomEquiv s (simplicialUndercategory p)).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change_id,
    simplicialUndercategoryHomEquiv_change_id, ← Category.assoc (simplicialJoinBifunctor.map _),
    ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.id_comp, Category.assoc, Category.assoc]

private theorem undercategoryChange_congr {A B X S : SSet.{u}}
    {p : B ⟶ X} {r : A ⟶ S} {i₁ i₂ : A ⟶ B} {q₁ q₂ : X ⟶ S}
    {h₁ : i₁ ≫ p ≫ q₁ = r} {h₂ : i₂ ≫ p ≫ q₂ = r}
    (hi : i₁ = i₂) (hq : q₁ = q₂) :
    simplicialUndercategoryChange p i₁ q₁ h₁ = simplicialUndercategoryChange p i₂ q₂ h₂ := by
  subst hi; subst hq; rfl

private theorem undercategoryChange_id {A X : SSet.{u}} (p : A ⟶ X)
    (h : 𝟙 A ≫ p ≫ 𝟙 X = p := by simp) :
    simplicialUndercategoryChange (r := p) p (𝟙 A) (𝟙 X) h = 𝟙 _ := by
  apply (simplicialUndercategoryHomEquiv p (simplicialUndercategory p)).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change_id]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-! ### Section 1: Relative colimits, relative initiality, and basic stability lemmas -/

/-- The comparison map `C_{c/} ⟶ C ×_D D_{p(c)/}` testing whether a vertex `c` of `C` is
`p`-initial (the `K = ∅` case of HTT Definition 4.3.1.1). -/
def relativeInitialComparison {C D : SSet.{u}} (p : C ⟶ D) (c : C _⦋0⦌) :
    simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      pullback p (simplicialUndercategoryProjection
        (SSet.const (p.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ D)) :=
  pullback.lift
    (simplicialUndercategoryProjection (pt c))
    (simplicialUndercategoryChange (pt c) (𝟙 Δ[0]) p
      (by rw [Category.id_comp, SSet.const_comp]))
    (by
      rw [simplicialUndercategoryChange_projection])

@[reassoc (attr := simp)]
theorem relativeInitialComparison_fst {C D : SSet.{u}} (p : C ⟶ D) (c : C _⦋0⦌) :
    relativeInitialComparison p c ≫ pullback.fst _ _ =
      simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeInitialComparison_snd {C D : SSet.{u}} (p : C ⟶ D) (c : C _⦋0⦌) :
    relativeInitialComparison p c ≫ pullback.snd _ _ =
      simplicialUndercategoryChange (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) (𝟙 Δ[0]) p
        (by rw [Category.id_comp, SSet.const_comp]) :=
  pullback.lift_snd _ _ _

/-- A vertex `c` of `C` is `p`-initial (the `K = ∅` case of HTT Definition 4.3.1.1) if the
comparison map `C_{c/} ⟶ C ×_D D_{p(c)/}` is a trivial Kan fibration. -/
@[expose]
def IsRelativeInitial {C D : SSet.{u}} (p : C ⟶ D) (c : C _⦋0⦌) : Prop :=
  trivialKanFibrations (relativeInitialComparison p c)

/-- A diagram `f : K ⋆ Δ[0] ⟶ C` is a `p`-colimit diagram (HTT Definition 4.3.1.1) if the
relative undercategory comparison `C_{f/} ⟶ C_{f₀/} ×_{D_{(f₀ ≫ p)/}} D_{(f ≫ p)/}` is a
trivial Kan fibration. -/
@[expose]
def IsRelativeColimit {K C D : SSet.{u}} (p : C ⟶ D)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : Prop :=
  trivialKanFibrations
    (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) f p)

/-- The canonical identity vertex `id_d` of the point undercategory `D_{d/}`. -/
def simplicialUndercategoryIdVertex {D : SSet.{u}} (d : D _⦋0⦌) :
    (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv (pt d)).symm ⟨SSet.const d, SSet.comp_const _ _⟩

private theorem simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv {K C : SSet.{u}} (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialUndercategoryHomEquiv p Δ[0] (pt c)).val =
      (simplicialUndercategoryVertexEquiv p c).val := by
  obtain ⟨f, rfl⟩ := (simplicialUndercategoryVertexEquiv p).symm.surjective c
  rw [Equiv.apply_symm_apply, simplicialUndercategoryVertexEquiv_symm_apply]
  have hpt : pt (SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv p Δ[0]).symm f)) =
      (simplicialUndercategoryHomEquiv p Δ[0]).symm f := by
    apply SSet.yonedaEquiv.injective
    exact SSet.yonedaEquiv_const _
  rw [hpt, Equiv.apply_symm_apply]

@[simp]
theorem simplicialUndercategoryProjection_app_idVertex {D : SSet.{u}} (d : D _⦋0⦌) :
    (simplicialUndercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app
      (op ⦋0⦌) (simplicialUndercategoryIdVertex d) = d := by
  have h : pt (simplicialUndercategoryIdVertex d) ≫ simplicialUndercategoryProjection (pt d) =
      simplicialJoinInr Δ[0] Δ[0] ≫
        (simplicialUndercategoryHomEquiv (pt d) Δ[0] (pt (simplicialUndercategoryIdVertex d))).val :=
    simplicialUndercategoryProjection_homEquiv (pt d) (pt (simplicialUndercategoryIdVertex d))
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.const_comp, SSet.yonedaEquiv_const, simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv,
    simplicialUndercategoryIdVertex, Equiv.apply_symm_apply, SSet.comp_const,
    SSet.yonedaEquiv_const] at h'
  exact h'

/-- The vertex `(c, id_{p(c)})` of the fiber product `C ×_D D_{p(c)/}` appearing in
HTT Lemma 4.3.1.13. -/
def relativeInitialTargetVertex {C D : SSet.{u}} (p : C ⟶ D) (c : C _⦋0⦌) :
    (pullback p (simplicialUndercategoryProjection
      (SSet.const (p.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ D))) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (pt c)
    (pt (simplicialUndercategoryIdVertex (p.app (op ⦋0⦌) c)))
    (by
      rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_app_idVertex]))

theorem const_relativeInitialTargetVertex {C D : SSet.{u}} (p : C ⟶ D) (c : C _⦋0⦌) :
    (SSet.const (relativeInitialTargetVertex p c) : (Δ[0] : SSet.{u}) ⟶ _) =
      pullback.lift
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
        (SSet.const (simplicialUndercategoryIdVertex (p.app (op ⦋0⦌) c)))
        (by
          rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_app_idVertex]) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

@[simp]
theorem relativeInitialTargetVertex_fst {C D : SSet.{u}} (p : C ⟶ D) (c : C _⦋0⦌) :
    (pullback.fst p (simplicialUndercategoryProjection
      (SSet.const (p.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ D))).app
        (op ⦋0⦌) (relativeInitialTargetVertex p c) = c := by
  have h : pt (relativeInitialTargetVertex p c) ≫ pullback.fst _ _ = pt c := by
    dsimp only [pt]
    rw [const_relativeInitialTargetVertex, pullback.lift_fst]
  have h' := congrArg SSet.yonedaEquiv h
  simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using h'

@[simp]
theorem relativeInitialTargetVertex_snd {C D : SSet.{u}} (p : C ⟶ D) (c : C _⦋0⦌) :
    (pullback.snd p (simplicialUndercategoryProjection
      (SSet.const (p.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ D))).app
        (op ⦋0⦌) (relativeInitialTargetVertex p c) =
      simplicialUndercategoryIdVertex (p.app (op ⦋0⦌) c) := by
  have h : pt (relativeInitialTargetVertex p c) ≫ pullback.snd _ _ =
      pt (simplicialUndercategoryIdVertex (p.app (op ⦋0⦌) c)) := by
    dsimp only [pt]
    rw [const_relativeInitialTargetVertex, pullback.lift_snd]
  have h' := congrArg SSet.yonedaEquiv h
  simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using h'

/-- An isomorphism of simplicial sets preserves strong initiality of vertices. -/
private theorem isInitial_of_iso {X Y : SSet.{u}} (e : X ≅ Y) {x : X _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial X x) :
    LeanFormalizations.Quasicategories.IsInitial Y (e.hom.app (op ⦋0⦌) x) :=
  (isInitial_iff_of_iso e x).1 hx

/-- An isomorphism of arrows preserves `IsRelativeInitial`. -/
private theorem isRelativeInitial_of_iso {C D C' D' : SSet.{u}}
    {p : C ⟶ D} {p' : C' ⟶ D'} (eC : C ≅ C') (eD : D ≅ D')
    (w : p ≫ eD.hom = eC.hom ≫ p') (c : C _⦋0⦌) :
    IsRelativeInitial p c ↔ IsRelativeInitial p' (eC.hom.app (op ⦋0⦌) c) := by
  have hd : p'.app (op ⦋0⦌) (eC.hom.app (op ⦋0⦌) c) = eD.hom.app (op ⦋0⦌) (p.app (op ⦋0⦌) c) := by
    have h := ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌)) c
    exact h.symm
  let gC := simplicialUndercategoryChange (r := pt (eC.hom.app (op ⦋0⦌) c))
    (pt c) (𝟙 Δ[0]) eC.hom (by rw [Category.id_comp, SSet.const_comp])
  let gCinv := simplicialUndercategoryChange (r := pt c)
    (pt (eC.hom.app (op ⦋0⦌) c)) (𝟙 Δ[0]) eC.inv
    (by
      rw [Category.id_comp, SSet.const_comp]
      congr 1
      exact ConcreteCategory.congr_hom (congr_app eC.hom_inv_id (op ⦋0⦌)) c)
  let eUC : simplicialUndercategory (pt c) ≅
      simplicialUndercategory (pt (eC.hom.app (op ⦋0⦌) c)) :=
    { hom := gC
      inv := gCinv
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv (pt c) _).injective; apply Subtype.ext
        simp only [gC, gCinv, simplicialUndercategoryHomEquiv_change,
          simplicialUndercategoryHomEquiv_change_id, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.assoc, eC.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv (pt (eC.hom.app (op ⦋0⦌) c)) _).injective
        apply Subtype.ext
        simp only [gC, gCinv, simplicialUndercategoryHomEquiv_change,
          simplicialUndercategoryHomEquiv_change_id, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.assoc, eC.inv_hom_id, Category.comp_id] }
  let gD := simplicialUndercategoryChange
    (r := pt (p'.app (op ⦋0⦌) (eC.hom.app (op ⦋0⦌) c)))
    (pt (p.app (op ⦋0⦌) c)) (𝟙 Δ[0]) eD.hom
    (by rw [Category.id_comp, SSet.const_comp, hd])
  let gDinv := simplicialUndercategoryChange (r := pt (p.app (op ⦋0⦌) c))
    (pt (p'.app (op ⦋0⦌) (eC.hom.app (op ⦋0⦌) c))) (𝟙 Δ[0]) eD.inv
    (by
      rw [Category.id_comp, SSet.const_comp, hd]
      congr 1
      exact ConcreteCategory.congr_hom (congr_app eD.hom_inv_id (op ⦋0⦌)) _)
  let eUD : simplicialUndercategory (pt (p.app (op ⦋0⦌) c)) ≅
      simplicialUndercategory (pt (p'.app (op ⦋0⦌) (eC.hom.app (op ⦋0⦌) c))) :=
    { hom := gD
      inv := gDinv
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv (pt (p.app (op ⦋0⦌) c)) _).injective
        apply Subtype.ext
        simp only [gD, gDinv, simplicialUndercategoryHomEquiv_change,
          simplicialUndercategoryHomEquiv_change_id, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.assoc, eD.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv
          (pt (p'.app (op ⦋0⦌) (eC.hom.app (op ⦋0⦌) c))) _).injective
        apply Subtype.ext
        simp only [gD, gDinv, simplicialUndercategoryHomEquiv_change,
          simplicialUndercategoryHomEquiv_change_id, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.assoc, eD.inv_hom_id, Category.comp_id] }
  let eBase : pullback p (simplicialUndercategoryProjection (pt (p.app (op ⦋0⦌) c))) ≅
      pullback p' (simplicialUndercategoryProjection
        (pt (p'.app (op ⦋0⦌) (eC.hom.app (op ⦋0⦌) c)))) :=
    pullbackMapIso _ _ _ _ eC eUD eD w
      (simplicialUndercategoryChange_projection _ _ _ _).symm
  have hsq : relativeInitialComparison p c ≫ eBase.hom =
      eUC.hom ≫ relativeInitialComparison p' (eC.hom.app (op ⦋0⦌) c) := by
    apply pullback.hom_ext
    · simp only [eBase, pullbackMapIso, Category.assoc, pullback.lift_fst]
      rw [relativeInitialComparison_fst_assoc, relativeInitialComparison_fst]
      exact (simplicialUndercategoryChange_projection _ _ _ _).symm
    · simp only [eBase, pullbackMapIso, Category.assoc, pullback.lift_snd]
      rw [relativeInitialComparison_snd_assoc, relativeInitialComparison_snd]
      apply (simplicialUndercategoryHomEquiv _ _).injective; apply Subtype.ext
      simp only [eUC, eUD, gC, gD, simplicialUndercategoryHomEquiv_change,
        simplicialUndercategoryHomEquiv_change_id, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.assoc, w]
  exact trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk eUC eBase hsq.symm)

/-- Any left fibration over a quasicategory is a categorical fibration. -/
theorem categoricalFibrations_of_isLeftFibration {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsLeftFibration p) : categoricalFibrations p := by
  have hInner : InnerFibration p := ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hp _ i hi⟩
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  rw [SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  refine ⟨hInner, fun a e ha he ↦ ?_⟩
  have h0 : HasLiftingProperty (horn (0 + 1) (0 : Fin 2)).ι p := hp 0 0 (by decide)
  let e_edge := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have hLiftδ1 : HasLiftingProperty (stdSimplex.δ.{u} (1 : Fin 2)) p := by
    let i0 : (Δ[0] : SSet.{u}) ⟶ (Λ[0 + 1, (0 : Fin 2)] : SSet.{u}) :=
      horn.ι (0 : Fin 2) (1 : Fin 2) (by decide)
    let i0inv : (Λ[0 + 1, (0 : Fin 2)] : SSet.{u}) ⟶ Δ[0] :=
      stdSimplex.isTerminalObj₀.from _
    have hi0 : i0 ≫ (horn (0 + 1) (0 : Fin 2)).ι = stdSimplex.δ (1 : Fin 2) :=
      horn.ι_ι _ _ _
    have hcomp1 : i0 ≫ i0inv = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hcomp2 : i0inv ≫ i0 = 𝟙 _ := by
      apply horn.hom_ext
      intro j hj
      obtain rfl : j = 1 := by
        fin_cases j
        · exact absurd rfl hj
        · rfl
      rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp]
      change SSet.yonedaEquiv (i0 ≫ i0inv ≫ i0) = SSet.yonedaEquiv i0
      rw [← Category.assoc, hcomp1, Category.id_comp]
    have hIso : Arrow.mk (stdSimplex.δ.{u} (1 : Fin 2)) ≅
        Arrow.mk (horn (0 + 1) (0 : Fin 2)).ι :=
      Arrow.isoMk ⟨i0, i0inv, hcomp1, hcomp2⟩ (Iso.refl _) (by simp [hi0])
    exact (HasLiftingProperty.iff_of_arrow_iso_left hIso p).2 h0
  let sq : CommSq a (stdSimplex.δ (1 : Fin 2)) p e := ⟨ha⟩
  obtain ⟨l⟩ := (hLiftδ1.sq_hasLift sq).exists_lift
  refine ⟨l.l, l.fac_left, l.fac_right, ?_⟩
  apply (isIso_homMk_iff_nonempty_invStruct _).1
  apply isIso_homMk_of_isLeftFibration p hp
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  obtain ⟨I⟩ := he
  exact ⟨I.ofEq (by
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
      l.fac_right])⟩

/-- If `s ≫ φ = φ'` where `φ` and `φ'` are left fibrations into a quasicategory `B` and `s` is
a categorical equivalence, then `φ'` is a trivial Kan fibration if and only if `φ` is. -/
private theorem trivialKanFibrations_iff_of_comp_categoricalEquivalence {X Y B : SSet.{u}}
    [B.Quasicategory] {s : X ⟶ Y} {φ : Y ⟶ B} {φ' : X ⟶ B} (w : s ≫ φ = φ')
    (hs : SSet.categoricalEquivalences s) (hφ : IsLeftFibration φ) (hφ' : IsLeftFibration φ') :
    trivialKanFibrations φ' ↔ trivialKanFibrations φ := by
  have hφ_fib : SSet.categoricalFibrations φ := categoricalFibrations_of_isLeftFibration hφ
  have hφ'_fib : SSet.categoricalFibrations φ' := categoricalFibrations_of_isLeftFibration hφ'
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  constructor
  · intro h
    refine ⟨hφ_fib, ?_⟩
    exact SSet.categoricalEquivalences.of_precomp s φ hs (w ▸ h.2)
  · intro h
    refine ⟨hφ'_fib, ?_⟩
    rw [← w]
    exact SSet.categoricalEquivalences.comp_mem _ _ hs h.2

/-- Isomorphism `(C ×_E E')_{j/} ≅ C_{(j ≫ fst)/} ×_{E_{(j ≫ fst ≫ q)/}} E'_{(j ≫ snd)/}` for
any pullback square `C' = C ×_E E'` and any diagram `j : K ⟶ C'`. -/
def simplicialUndercategoryPullbackIso {K C' C E' E : SSet.{u}}
    {fst : C' ⟶ C} {snd : C' ⟶ E'} {q : C ⟶ E} {s : E' ⟶ E}
    (pb : IsPullback fst snd q s) (j : K ⟶ C') :
    simplicialUndercategory j ≅
      pullback
        (simplicialUndercategoryChange (r := j ≫ fst ≫ q) (j ≫ fst) (𝟙 K) q (by simp))
        (simplicialUndercategoryChange (r := j ≫ fst ≫ q) (j ≫ snd) (𝟙 K) s
          (by simp [pb.w])) where
  hom := pullback.lift
    (simplicialUndercategoryChange (r := j ≫ fst) j (𝟙 K) fst (by simp))
    (simplicialUndercategoryChange (r := j ≫ snd) j (𝟙 K) snd (by simp))
    (by
      apply (simplicialUndercategoryHomEquiv _ _).injective
      apply Subtype.ext
      simp only [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change_id,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, pb.w])
  inv := by
    let P := pullback
      (simplicialUndercategoryChange (r := j ≫ fst ≫ q) (j ≫ fst) (𝟙 K) q (by simp))
      (simplicialUndercategoryChange (r := j ≫ fst ≫ q) (j ≫ snd) (𝟙 K) s (by simp [pb.w]))
    let extC := (simplicialUndercategoryHomEquiv (j ≫ fst) P (pullback.fst _ _)).val
    let extE' := (simplicialUndercategoryHomEquiv (j ≫ snd) P (pullback.snd _ _)).val
    have hExt : extC ≫ q = extE' ≫ s := by
      have h := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (j ≫ fst ≫ q) P z).val)
        (pullback.condition (f := simplicialUndercategoryChange (r := j ≫ fst ≫ q) (j ≫ fst)
          (𝟙 K) q (by simp))
          (g := simplicialUndercategoryChange (r := j ≫ fst ≫ q) (j ≫ snd) (𝟙 K) s
            (by simp [pb.w])))
      simpa only [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp] using h
    refine (simplicialUndercategoryHomEquiv j P).symm ⟨pb.lift extC extE' hExt, ?_⟩
    apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst]
      exact (simplicialUndercategoryHomEquiv (j ≫ fst) P (pullback.fst _ _)).property
    · rw [Category.assoc, pb.lift_snd]
      exact (simplicialUndercategoryHomEquiv (j ≫ snd) P (pullback.snd _ _)).property
  hom_inv_id := by
    let U := simplicialUndercategory j
    let h : U ⟶ pullback
        (simplicialUndercategoryChange (r := j ≫ fst ≫ q) (j ≫ fst) (𝟙 K) q (by simp))
        (simplicialUndercategoryChange (r := j ≫ fst ≫ q) (j ≫ snd) (𝟙 K) s (by simp [pb.w])) :=
      pullback.lift
        (simplicialUndercategoryChange (r := j ≫ fst) j (𝟙 K) fst (by simp))
        (simplicialUndercategoryChange (r := j ≫ snd) j (𝟙 K) snd (by simp))
        ((undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr rfl pb.w).trans
            (undercategoryChange_comp _ _ _ _ _ _ _).symm))
    apply (simplicialUndercategoryHomEquiv j U).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst]
      have h1 := simplicialUndercategoryHomEquiv_naturality (j ≫ fst) h (pullback.fst _ _)
      rw [pullback.lift_fst, simplicialUndercategoryHomEquiv_change_id] at h1
      rw [← h1]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    · rw [Category.assoc, pb.lift_snd]
      have h1 := simplicialUndercategoryHomEquiv_naturality (j ≫ snd) h (pullback.snd _ _)
      rw [pullback.lift_snd, simplicialUndercategoryHomEquiv_change_id] at h1
      rw [← h1]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
  inv_hom_id := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      rw [pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv (j ≫ fst) _).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change]
      simp only [Equiv.apply_symm_apply, pb.lift_fst, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      rw [pullback.lift_snd]
      apply (simplicialUndercategoryHomEquiv (j ≫ snd) _).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change]
      simp only [Equiv.apply_symm_apply, pb.lift_snd, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]

theorem simplicialUndercategoryPullbackIso_hom_fst {K C' C E' E : SSet.{u}}
    {fst : C' ⟶ C} {snd : C' ⟶ E'} {q : C ⟶ E} {s : E' ⟶ E}
    (pb : IsPullback fst snd q s) (j : K ⟶ C') :
    (simplicialUndercategoryPullbackIso pb j).hom ≫ pullback.fst _ _ =
      simplicialUndercategoryChange (r := j ≫ fst) j (𝟙 K) fst (by simp) :=
  pullback.lift_fst _ _ _

theorem simplicialUndercategoryPullbackIso_hom_snd {K C' C E' E : SSet.{u}}
    {fst : C' ⟶ C} {snd : C' ⟶ E'} {q : C ⟶ E} {s : E' ⟶ E}
    (pb : IsPullback fst snd q s) (j : K ⟶ C') :
    (simplicialUndercategoryPullbackIso pb j).hom ≫ pullback.snd _ _ =
      simplicialUndercategoryChange (r := j ≫ snd) j (𝟙 K) snd (by simp) :=
  pullback.lift_snd _ _ _

/-- The associativity isomorphism of simplicial joins gives an isomorphism
`C_{f/} ≅ (C_{f₀/})_{c/}` for any cone `f : K ⋆ Δ[0] ⟶ C`, where `f₀ = inl ≫ f` and `c` is the
vertex of `C_{f₀/}` corresponding to `f`. -/
def simplicialUndercategoryConeVertexIso {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategory f ≅
      simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f)) := by
  let f₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let c : (simplicialUndercategory f₀) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv f₀).symm ⟨f, rfl⟩
  have hconst_ext : (simplicialUndercategoryHomEquiv f₀ Δ[0] (pt c)).val = f := by
    rw [simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
    exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv f₀).apply_symm_apply ⟨f, rfl⟩)
  let U := simplicialUndercategory f
  let V := simplicialUndercategory (pt c)
  let z : simplicialJoin (simplicialJoin K Δ[0]) U ⟶ C :=
    (simplicialUndercategoryHomEquiv f U (𝟙 U)).val
  have hz : simplicialJoinInl (simplicialJoin K Δ[0]) U ≫ z = f :=
    (simplicialUndercategoryHomEquiv f U (𝟙 U)).property
  let g : simplicialJoin Δ[0] U ⟶ simplicialUndercategory f₀ :=
    (simplicialUndercategoryHomEquiv f₀ (simplicialJoin Δ[0] U)).symm
      ⟨(simplicialJoinAssocIso K Δ[0] U).inv ≫ z, by
        rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc, hz]⟩
  let homMap : U ⟶ V :=
    (simplicialUndercategoryHomEquiv (pt c) U).symm ⟨g, by
      apply (simplicialUndercategoryHomEquiv f₀ Δ[0]).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality, hconst_ext]
      simp only [g, Equiv.apply_symm_apply]
      rw [← Category.assoc, ← inl_simplicialJoinAssocIso_hom,
        Category.assoc (simplicialJoinInl _ _), Iso.hom_inv_id, Category.comp_id, hz]⟩
  let w : simplicialJoin Δ[0] V ⟶ simplicialUndercategory f₀ :=
    (simplicialUndercategoryHomEquiv (pt c) V (𝟙 V)).val
  have hw : simplicialJoinInl Δ[0] V ≫ w = pt c :=
    (simplicialUndercategoryHomEquiv (pt c) V (𝟙 V)).property
  let h : simplicialJoin K (simplicialJoin Δ[0] V) ⟶ C :=
    (simplicialUndercategoryHomEquiv f₀ (simplicialJoin Δ[0] V) w).val
  let invMap : V ⟶ U :=
    (simplicialUndercategoryHomEquiv f V).symm ⟨(simplicialJoinAssocIso K Δ[0] V).hom ≫ h, by
      rw [← Category.assoc, inl_simplicialJoinAssocIso_hom,
        ← simplicialUndercategoryHomEquiv_naturality, hw, hconst_ext]⟩
  refine
    { hom := homMap
      inv := invMap
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (simplicialUndercategoryHomEquiv f U).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    have hnat : simplicialJoinBifunctor.map (𝟙 (simplicialJoin K Δ[0]) ×ₘ homMap) ≫
        (simplicialJoinAssocIso K Δ[0] V).hom =
        (simplicialJoinAssocIso K Δ[0] U).hom ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ homMap)) := by
      have hn := simplicialJoinAssocIso_naturality (𝟙 K) (𝟙 (Δ[0] : SSet.{u})) homMap
      simpa only [← prod_id, CategoryTheory.Functor.map_id] using hn
    rw [← Category.assoc, hnat, Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    have hcomp := simplicialUndercategoryHomEquiv_naturality (pt c) homMap (𝟙 V)
    rw [Category.comp_id] at hcomp
    dsimp only [w]
    rw [← hcomp]
    dsimp only [homMap, g]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]
  · apply (simplicialUndercategoryHomEquiv (pt c) V).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [homMap]
    rw [Equiv.apply_symm_apply]
    apply (simplicialUndercategoryHomEquiv f₀ (simplicialJoin Δ[0] V)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [g]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have hnat : simplicialJoinBifunctor.map
          (𝟙 K ×ₘ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ invMap)) ≫
          (simplicialJoinAssocIso K Δ[0] U).inv =
        (simplicialJoinAssocIso K Δ[0] V).inv ≫
          simplicialJoinBifunctor.map (𝟙 (simplicialJoin K Δ[0]) ×ₘ invMap) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      have hn := simplicialJoinAssocIso_naturality (𝟙 K) (𝟙 (Δ[0] : SSet.{u})) invMap
      simpa only [← prod_id, CategoryTheory.Functor.map_id] using hn.symm
    rw [hnat, Category.assoc]
    dsimp only [z]
    rw [← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

theorem simplicialUndercategoryConeVertexIso_hom_projection {K C : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryConeVertexIso f).hom ≫
      simplicialUndercategoryProjection
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm
          ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f)) =
      simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f) f
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp) := by
  let f₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let U := simplicialUndercategory f
  apply (simplicialUndercategoryHomEquiv f₀ U).injective
  apply Subtype.ext
  rw [simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryHomEquiv_naturality]
  simp only [simplicialUndercategoryConeVertexIso, f₀, Equiv.apply_symm_apply]
  rw [simplicialUndercategoryHomEquiv_change_id, Category.comp_id, ← Category.assoc]
  have h1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr Δ[0] U) ≫
      (simplicialJoinAssocIso K Δ[0] U).inv =
      simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 U) := by
    rw [Iso.comp_inv_eq]
    exact (mapInl_simplicialJoinAssocIso_hom K Δ[0] U).symm
  rw [h1]

theorem simplicialUndercategoryConeVertexIso_naturality {K C D : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (p : C ⟶ D) :
    (simplicialUndercategoryConeVertexIso f).hom ≫
      simplicialUndercategoryChange
        (r := (SSet.const ((simplicialUndercategoryVertexEquiv
          ((simplicialJoinInl K Δ[0] ≫ f) ≫ p)).symm ⟨f ≫ p, (Category.assoc _ _ _).symm⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory ((simplicialJoinInl K Δ[0] ≫ f) ≫ p)))
        (SSet.const ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) :
          (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f))
        (𝟙 Δ[0])
        (simplicialUndercategoryPostcomp (simplicialJoinInl K Δ[0] ≫ f) p)
        (by
          rw [Category.id_comp, SSet.const_comp]
          congr 1
          apply (simplicialUndercategoryVertexEquiv _).injective
          apply Subtype.ext
          rw [simplicialUndercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]) =
      simplicialUndercategoryChange (r := f ≫ p) f (𝟙 _) p (by simp) ≫
        (simplicialUndercategoryConeVertexIso (f ≫ p)).hom ≫
        (eqToIso (by
          have h : ∀ {g₁ g₂ : K ⟶ D} (_ : g₁ = g₂)
              (h1 : simplicialJoinInl K Δ[0] ≫ f ≫ p = g₁)
              (h2 : simplicialJoinInl K Δ[0] ≫ f ≫ p = g₂),
              simplicialUndercategory (pt ((simplicialUndercategoryVertexEquiv g₁).symm ⟨f ≫ p, h1⟩)) =
                simplicialUndercategory (pt ((simplicialUndercategoryVertexEquiv g₂).symm ⟨f ≫ p, h2⟩)) := by
            rintro g₁ _ rfl _ _; rfl
          exact h (Category.assoc (simplicialJoinInl K Δ[0]) f p).symm rfl
            (Category.assoc _ _ _).symm)).hom := by
  let U := simplicialUndercategory f
  let f₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let cp := (simplicialUndercategoryVertexEquiv (f₀ ≫ p)).symm ⟨f ≫ p, (Category.assoc _ _ _).symm⟩
  apply (simplicialUndercategoryHomEquiv (pt cp) U).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  apply (simplicialUndercategoryHomEquiv (f₀ ≫ p) (simplicialJoin Δ[0] U)).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_postcomp]
  have hcast : ∀ {g₁ g₂ : K ⟶ D} (hg : g₁ = g₂)
      (h1 : simplicialJoinInl K Δ[0] ≫ f ≫ p = g₁)
      (h2 : simplicialJoinInl K Δ[0] ≫ f ≫ p = g₂)
      (z : U ⟶ simplicialUndercategory (pt ((simplicialUndercategoryVertexEquiv g₁).symm ⟨f ≫ p, h1⟩))),
      (simplicialUndercategoryHomEquiv g₂ (simplicialJoin Δ[0] U)
        (simplicialUndercategoryHomEquiv (pt ((simplicialUndercategoryVertexEquiv g₂).symm ⟨f ≫ p, h2⟩)) U
          (z ≫ (eqToIso (by cases hg; rfl)).hom)).val).val =
      (simplicialUndercategoryHomEquiv g₁ (simplicialJoin Δ[0] U)
        (simplicialUndercategoryHomEquiv (pt ((simplicialUndercategoryVertexEquiv g₁).symm ⟨f ≫ p, h1⟩)) U
          z).val).val := by
    rintro g₁ _ rfl _ _ z; simp
  rw [← Category.assoc, hcast (Category.assoc (simplicialJoinInl K Δ[0]) f p).symm rfl
    (Category.assoc _ _ _).symm]
  rw [simplicialUndercategoryHomEquiv_naturality]
  simp only [simplicialUndercategoryConeVertexIso, f₀, U, Equiv.apply_symm_apply]
  rw [simplicialUndercategoryHomEquiv_naturality]
  change _ =
    simplicialJoinBifunctor.map _ ≫
      ((simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f ≫ p)
          (simplicialJoin Δ[0] (simplicialUndercategory (f ≫ p))))
        ((simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f ≫ p)
          (simplicialJoin Δ[0] (simplicialUndercategory (f ≫ p)))).symm _)).val
  rw [Equiv.apply_symm_apply, ← Category.assoc (simplicialJoinBifunctor.map _)]
  have hnat : simplicialJoinBifunctor.map
      (𝟙 K ×ₘ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ
        simplicialUndercategoryChange (r := f ≫ p) f (𝟙 _) p (by simp))) ≫
      (simplicialJoinAssocIso K Δ[0] _).inv =
      (simplicialJoinAssocIso K Δ[0] U).inv ≫
        simplicialJoinBifunctor.map (𝟙 (simplicialJoin K Δ[0]) ×ₘ
          simplicialUndercategoryChange (r := f ≫ p) f (𝟙 _) p (by simp)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    have hn := simplicialJoinAssocIso_naturality (𝟙 K) (𝟙 (Δ[0] : SSet.{u}))
      (simplicialUndercategoryChange (r := f ≫ p) f (𝟙 _) p (by simp))
    simpa only [← prod_id, CategoryTheory.Functor.map_id] using hn.symm
  rw [hnat, Category.assoc, Category.assoc, ← simplicialUndercategoryHomEquiv_naturality,
    Category.comp_id, simplicialUndercategoryHomEquiv_change_id]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- Reduction of relative colimits to relative initiality: a diagram `f : K ⋆ Δ[0] ⟶ C` is a
`p`-colimit diagram if and only if the corresponding vertex `c` of `C_{f₀/}` is
`p_{f₀/}`-initial. -/
theorem isRelativeColimit_iff_isRelativeInitial_undercategory {K C D : SSet.{u}}
    (p : C ⟶ D) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimit p f ↔
      IsRelativeInitial (simplicialUndercategoryPostcomp (simplicialJoinInl K Δ[0] ≫ f) p)
        ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) := by
  let f₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let c := (simplicialUndercategoryVertexEquiv f₀).symm ⟨f, rfl⟩
  let pf₀ := simplicialUndercategoryPostcomp f₀ p
  let cp := (simplicialUndercategoryVertexEquiv (f₀ ≫ p)).symm ⟨f ≫ p, (Category.assoc _ _ _).symm⟩
  have hcp : pf₀.app (op ⦋0⦌) c = cp := by
    apply (simplicialUndercategoryVertexEquiv (f₀ ≫ p)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_postcomp]
    simp only [c, cp, Equiv.apply_symm_apply]
  let eTop := simplicialUndercategoryConeVertexIso f
  have hEqObj : simplicialUndercategory
        (pt ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f ≫ p)).symm
          ⟨f ≫ p, rfl⟩)) =
      simplicialUndercategory (pt (pf₀.app (op ⦋0⦌) c)) := by
    rw [hcp]
    have h : ∀ {g₁ g₂ : K ⟶ D} (hg : g₁ = g₂)
        (h1 : simplicialJoinInl K Δ[0] ≫ f ≫ p = g₁)
        (h2 : simplicialJoinInl K Δ[0] ≫ f ≫ p = g₂),
        simplicialUndercategory (pt ((simplicialUndercategoryVertexEquiv g₁).symm ⟨f ≫ p, h1⟩)) =
          simplicialUndercategory (pt ((simplicialUndercategoryVertexEquiv g₂).symm ⟨f ≫ p, h2⟩)) := by
      rintro g₁ _ rfl _ _; rfl
    exact h (Category.assoc (simplicialJoinInl K Δ[0]) f p).symm rfl (Category.assoc _ _ _).symm
  let eR : simplicialUndercategory (f ≫ p) ≅
      simplicialUndercategory (pt (pf₀.app (op ⦋0⦌) c)) :=
    (simplicialUndercategoryConeVertexIso (f ≫ p)).trans (eqToIso hEqObj)
  have heR_proj : eR.hom ≫ simplicialUndercategoryProjection (pt (pf₀.app (op ⦋0⦌) c)) =
      simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f ≫ p) (f ≫ p)
        (simplicialJoinInl K Δ[0]) (𝟙 D) (by simp) ≫
        (eqToIso (congrArg simplicialUndercategory
          (Category.assoc (simplicialJoinInl K Δ[0]) f p).symm)).hom := by
    have h1 : ∀ {g₁ g₂ : K ⟶ D} (hg : g₁ = g₂)
        (h1 : simplicialJoinInl K Δ[0] ≫ f ≫ p = g₁)
        (h2 : simplicialJoinInl K Δ[0] ≫ f ≫ p = g₂)
        (v : (simplicialUndercategory g₂) _⦋0⦌)
        (hv : v = (simplicialUndercategoryVertexEquiv g₂).symm ⟨f ≫ p, h2⟩),
        (eqToIso (by cases hg; rw [hv])).hom ≫ simplicialUndercategoryProjection (pt v) =
          simplicialUndercategoryProjection (pt ((simplicialUndercategoryVertexEquiv g₁).symm
            ⟨f ≫ p, h1⟩)) ≫ (eqToIso (congrArg simplicialUndercategory hg)).hom := by
      rintro g₁ _ rfl h1 h2 _ rfl
      simp
    change (simplicialUndercategoryConeVertexIso (f ≫ p)).hom ≫
      (eqToIso hEqObj).hom ≫ simplicialUndercategoryProjection (pt (pf₀.app (op ⦋0⦌) c)) = _
    rw [h1 (Category.assoc _ _ _).symm rfl (Category.assoc _ _ _).symm (pf₀.app (op ⦋0⦌) c) hcp,
      ← Category.assoc, simplicialUndercategoryConeVertexIso_hom_projection]
  have hPost : simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f ≫ p)
      (simplicialJoinInl K Δ[0] ≫ f) (𝟙 K) p (by simp) ≫
      (eqToIso (congrArg simplicialUndercategory
        (Category.assoc (simplicialJoinInl K Δ[0]) f p).symm)).hom =
      𝟙 _ ≫ pf₀ := by
    have h : ∀ {g : K ⟶ D} (hg : f₀ ≫ p = g) (hw : 𝟙 K ≫ f₀ ≫ p = g),
        simplicialUndercategoryChange (r := g) f₀ (𝟙 K) p hw ≫
          (eqToIso (congrArg simplicialUndercategory hg.symm)).hom =
        simplicialUndercategoryPostcomp f₀ p := by
      rintro _ rfl hw
      exact Category.comp_id _
    exact (h (Category.assoc _ _ _) _).trans (Category.id_comp _).symm
  let eBase : relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) f p ≅
      pullback pf₀ (simplicialUndercategoryProjection (pt (pf₀.app (op ⦋0⦌) c))) :=
    pullbackMapIso _ _ _ _ (Iso.refl _) eR
      (eqToIso (congrArg simplicialUndercategory (Category.assoc _ _ _).symm))
      hPost heR_proj.symm
  have hsq : simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) f p ≫ eBase.hom =
      eTop.hom ≫ relativeInitialComparison pf₀ c := by
    apply pullback.hom_ext
    · simp only [eBase, pullbackMapIso, Category.assoc, pullback.lift_fst,
        simplicialUndercategoryRelativeComparison_fst,
        relativeInitialComparison_fst, Iso.refl_hom, Category.comp_id]
      exact (simplicialUndercategoryConeVertexIso_hom_projection f).symm
    · simp only [eBase, pullbackMapIso, Category.assoc, pullback.lift_snd,
        relativeInitialComparison_snd]
      rw [simplicialUndercategoryRelativeComparison_snd_assoc]
      have hnat := simplicialUndercategoryConeVertexIso_naturality f p
      have hchange_eq : ∀ {v₁ v₂ : (simplicialUndercategory (f₀ ≫ p)) _⦋0⦌} (hv : v₁ = v₂)
          (h1 : 𝟙 Δ[0] ≫ pt c ≫ pf₀ = pt v₁) (h2 : 𝟙 Δ[0] ≫ pt c ≫ pf₀ = pt v₂),
          simplicialUndercategoryChange (pt c) (𝟙 Δ[0]) pf₀ h1 ≫
            (eqToIso (congrArg (fun v ↦ simplicialUndercategory (pt v)) hv)).hom =
          simplicialUndercategoryChange (pt c) (𝟙 Δ[0]) pf₀ h2 := by
        rintro v₁ _ rfl h1 h2
        exact Category.comp_id _
      have hnat' : eTop.hom ≫ simplicialUndercategoryChange (pt c) (𝟙 Δ[0]) pf₀
          (by rw [Category.id_comp, SSet.const_comp]) =
          simplicialUndercategoryChange (r := f ≫ p) f (𝟙 _) p (by simp) ≫ eR.hom := by
        calc eTop.hom ≫ simplicialUndercategoryChange (pt c) (𝟙 Δ[0]) pf₀ _
            = eTop.hom ≫ simplicialUndercategoryChange (pt c) (𝟙 Δ[0]) pf₀
                (by rw [Category.id_comp, SSet.const_comp, hcp]) ≫
                (eqToIso (congrArg (fun v ↦ simplicialUndercategory (pt v)) hcp.symm)).hom := by
              rw [hchange_eq hcp.symm]
          _ = (simplicialUndercategoryChange (r := f ≫ p) f (𝟙 _) p (by simp) ≫
                (simplicialUndercategoryConeVertexIso (f ≫ p)).hom ≫ (eqToIso _).hom) ≫
                (eqToIso (congrArg (fun v ↦ simplicialUndercategory (pt v)) hcp.symm)).hom := by
              rw [← Category.assoc, hnat]
          _ = _ := by
              simp only [eR, Iso.trans_hom, Category.assoc, eqToIso.hom, eqToHom_trans]
      exact hnat'.symm
  exact trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk eTop eBase hsq.symm)

/-- A vertex `c` is `p`-initial if and only if the corresponding diagram on `∅ ⋆ Δ[0] ≅ Δ[0]` is
a `p`-colimit diagram. -/
theorem isRelativeInitial_iff_isRelativeColimit_empty {C D : SSet.{u}}
    (p : C ⟶ D) (c : C _⦋0⦌) :
    IsRelativeInitial p c ↔
      IsRelativeColimit p
        ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let e₀ := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})
  let f : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C := e₀.inv ≫ pt c
  let f₀ : (⊥_ SSet.{u}) ⟶ C := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ f
  let eC : simplicialUndercategory f ≅ simplicialUndercategory (pt c) :=
    { hom := simplicialUndercategoryChange (r := pt c) f e₀.hom (𝟙 C) (by simp [f])
      inv := simplicialUndercategoryChange (r := f) (pt c) e₀.inv (𝟙 C) (by simp [f])
      hom_inv_id :=
        (undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr e₀.inv_hom_id (Category.comp_id _)).trans
            (undercategoryChange_id f))
      inv_hom_id :=
        (undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr e₀.hom_inv_id (Category.comp_id _)).trans
            (undercategoryChange_id (pt c))) }
  let eD : simplicialUndercategory (f ≫ p) ≅
      simplicialUndercategory (pt (p.app (op ⦋0⦌) c)) :=
    { hom := simplicialUndercategoryChange (r := pt (p.app (op ⦋0⦌) c)) (f ≫ p)
        e₀.hom (𝟙 D) (by simp [f, SSet.const_comp])
      inv := simplicialUndercategoryChange (r := f ≫ p) (pt (p.app (op ⦋0⦌) c))
        e₀.inv (𝟙 D) (by simp [f, SSet.const_comp])
      hom_inv_id :=
        (undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr e₀.inv_hom_id (Category.comp_id _)).trans
            (undercategoryChange_id (f ≫ p)))
      inv_hom_id :=
        (undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr e₀.hom_inv_id (Category.comp_id _)).trans
            (undercategoryChange_id (pt (p.app (op ⦋0⦌) c)))) }
  let : IsIso (simplicialUndercategoryProjection f₀) :=
    isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) f₀
  let : IsIso (simplicialUndercategoryProjection (f₀ ≫ p)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) (f₀ ≫ p)
  let eBase : relativeSimplicialUndercategory (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) f p ≅
      pullback p (simplicialUndercategoryProjection (pt (p.app (op ⦋0⦌) c))) :=
    pullbackMapIso _ _ _ _ (asIso (simplicialUndercategoryProjection f₀)) eD
      (asIso (simplicialUndercategoryProjection (f₀ ≫ p)))
      (simplicialUndercategoryChange_projection _ _ _ _)
      (by
        change simplicialUndercategoryChange (r := f₀ ≫ p) (f ≫ p) (simplicialJoinInl _ _) (𝟙 D)
            (by simp [f₀]) ≫ simplicialUndercategoryProjection (f₀ ≫ p) =
          eD.hom ≫ simplicialUndercategoryProjection (pt (p.app (op ⦋0⦌) c))
        rw [simplicialUndercategoryChange_projection, simplicialUndercategoryChange_projection])
  have hsq : simplicialUndercategoryRelativeComparison (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) f p ≫
      eBase.hom = eC.hom ≫ relativeInitialComparison p c := by
    apply pullback.hom_ext
    · simp only [eBase, pullbackMapIso, Category.assoc, pullback.lift_fst,
        relativeInitialComparison_fst, asIso_hom]
      rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst,
        simplicialUndercategoryChange_projection, simplicialUndercategoryChange_projection]
    · simp only [eBase, pullbackMapIso, Category.assoc, pullback.lift_snd,
        relativeInitialComparison_snd]
      rw [← Category.assoc, simplicialUndercategoryRelativeComparison_snd]
      dsimp only [eC, eD]
      exact (undercategoryChange_comp _ _ _ _ _ _ _).trans
        ((undercategoryChange_congr ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
          (undercategoryChange_comp _ _ _ _ _ _ _).symm)
  exact (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk eC eBase hsq.symm)).symm

/-- General base-change stability of relative colimits: if `p' : C' ⟶ D'` is a base change of
`p : C ⟶ D` along `s : E' ⟶ E` (for a triangle `p ≫ r = q`), then any `p`-colimit diagram
`f' ≫ fst` makes `f'` a `p'`-colimit diagram. -/
theorem isRelativeColimit_pullback_of_isRelativeColimit {K C D E E' : SSet.{u}}
    {p : C ⟶ D} {q : C ⟶ E} {r : D ⟶ E} (w : p ≫ r = q) (s : E' ⟶ E)
    (f' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q s)
    (hf : IsRelativeColimit p (f' ≫ pullback.fst q s)) :
    IsRelativeColimit (baseChangeMap w s) f' := by
  let C' := pullback q s
  let D' := pullback r s
  let p' := baseChangeMap w s
  let f := f' ≫ pullback.fst q s
  let f₀' := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f'
  let f₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  have hf₀ : f₀' ≫ pullback.fst q s = f₀ := by simp [f₀', f₀, f]
  have hf'p' : f' ≫ p' ≫ pullback.fst r s = f ≫ p := by
    rw [← Category.assoc, Category.assoc f', baseChangeMap_fst, ← Category.assoc]
  have hf'p'snd : f' ≫ p' ≫ pullback.snd r s = f' ≫ pullback.snd q s := by
    rw [baseChangeMap_snd]
  let comp' := simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) f' p'
  let comp := simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) f p
  let topMap : simplicialUndercategory f' ⟶ simplicialUndercategory f :=
    simplicialUndercategoryChange (r := f) f' (𝟙 _) (pullback.fst q s) (by simp [f])
  let botMap : relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) f' p' ⟶
      relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) f p :=
    pullback.map _ _ _ _
      (simplicialUndercategoryChange (r := f₀) f₀' (𝟙 K) (pullback.fst q s) (by simp [hf₀]))
      (simplicialUndercategoryChange (r := f ≫ p) (f' ≫ p') (𝟙 _) (pullback.fst r s)
        (by simp [hf'p']))
      (simplicialUndercategoryChange (r := f₀ ≫ p) (f₀' ≫ p') (𝟙 K) (pullback.fst r s)
        (by simp [f₀', f₀, hf'p']))
      (by
        exact (undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr rfl (baseChangeMap_fst w s)).trans
            (undercategoryChange_comp _ _ _ _ _ _ _).symm))
      (by
        exact (undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr ((Category.id_comp _).trans (Category.comp_id _).symm)
            ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
            (undercategoryChange_comp _ _ _ _ _ _ _).symm))
  have hsq_pb : comp' ≫ botMap = topMap ≫ comp := by
    apply pullback.hom_ext
    · calc (comp' ≫ botMap) ≫ pullback.fst _ _
          = comp' ≫ (botMap ≫ pullback.fst _ _) := Category.assoc _ _ _
        _ = comp' ≫ (pullback.fst _ _ ≫
              simplicialUndercategoryChange (r := f₀) f₀' (𝟙 K) (pullback.fst q s) (by simp [hf₀])) :=
            congrArg (comp' ≫ ·) (pullback.lift_fst _ _ _)
        _ = (comp' ≫ pullback.fst _ _) ≫
              simplicialUndercategoryChange (r := f₀) f₀' (𝟙 K) (pullback.fst q s) (by simp [hf₀]) :=
            (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := f₀') f' (simplicialJoinInl K Δ[0]) (𝟙 C')
              (by rw [Category.comp_id]) ≫
              simplicialUndercategoryChange (r := f₀) f₀' (𝟙 K) (pullback.fst q s) (by simp [hf₀]) :=
            congrArg (· ≫ _) (simplicialUndercategoryRelativeComparison_fst _ _ _)
        _ = topMap ≫ simplicialUndercategoryChange (r := f₀) f (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp [f₀]) :=
            (undercategoryChange_comp _ _ _ _ _ _ _).trans
              ((undercategoryChange_congr ((Category.id_comp _).trans (Category.comp_id _).symm)
                ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
                (undercategoryChange_comp _ _ _ _ _ _ _).symm)
        _ = topMap ≫ (comp ≫ pullback.fst _ _) :=
            congrArg (topMap ≫ ·) (simplicialUndercategoryRelativeComparison_fst _ _ _).symm
        _ = (topMap ≫ comp) ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
    · calc (comp' ≫ botMap) ≫ pullback.snd _ _
          = comp' ≫ (botMap ≫ pullback.snd _ _) := Category.assoc _ _ _
        _ = comp' ≫ (pullback.snd _ _ ≫
              simplicialUndercategoryChange (r := f ≫ p) (f' ≫ p') (𝟙 _) (pullback.fst r s)
                (by simp [hf'p'])) :=
            congrArg (comp' ≫ ·) (pullback.lift_snd _ _ _)
        _ = (comp' ≫ pullback.snd _ _) ≫
              simplicialUndercategoryChange (r := f ≫ p) (f' ≫ p') (𝟙 _) (pullback.fst r s)
                (by simp [hf'p']) :=
            (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := f' ≫ p') f' (𝟙 _) p' (by simp) ≫
              simplicialUndercategoryChange (r := f ≫ p) (f' ≫ p') (𝟙 _) (pullback.fst r s)
                (by simp [hf'p']) :=
            congrArg (· ≫ _) (simplicialUndercategoryRelativeComparison_snd _ _ _)
        _ = topMap ≫ simplicialUndercategoryChange (r := f ≫ p) f (𝟙 _) p (by simp) :=
            (undercategoryChange_comp _ _ _ _ _ _ _).trans
              ((undercategoryChange_congr rfl (baseChangeMap_fst w s)).trans
                (undercategoryChange_comp _ _ _ _ _ _ _).symm)
        _ = topMap ≫ (comp ≫ pullback.snd _ _) :=
            congrArg (topMap ≫ ·) (simplicialUndercategoryRelativeComparison_snd _ _ _).symm
        _ = (topMap ≫ comp) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm
  have hpb : IsPullback comp' topMap botMap comp := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq_pb) fun t ↦ ?_)
    have ht_w : t.fst ≫ botMap = t.snd ≫ comp := t.condition
    let extC := (simplicialUndercategoryHomEquiv f t.pt t.snd).val
    let extE' := (simplicialUndercategoryHomEquiv (f' ≫ p') t.pt (t.fst ≫ pullback.snd _ _)).val ≫
      pullback.snd r s
    have h1_snd : (simplicialUndercategoryHomEquiv (f' ≫ p') t.pt (t.fst ≫ pullback.snd _ _)).val ≫
        pullback.fst r s = extC ≫ p := by
      have heq : (t.fst ≫ pullback.snd _ _) ≫
          simplicialUndercategoryChange (r := f ≫ p) (f' ≫ p') (𝟙 _) (pullback.fst r s)
            (by simp [hf'p']) =
          t.snd ≫ simplicialUndercategoryChange (r := f ≫ p) f (𝟙 _) p (by simp) :=
        calc (t.fst ≫ pullback.snd _ _) ≫ _
            = t.fst ≫ (pullback.snd _ _ ≫ _) := Category.assoc _ _ _
          _ = t.fst ≫ (botMap ≫ pullback.snd _ _) :=
              congrArg (t.fst ≫ ·) (pullback.lift_snd _ _ _).symm
          _ = (t.fst ≫ botMap) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm
          _ = (t.snd ≫ comp) ≫ pullback.snd _ _ := congrArg (· ≫ pullback.snd _ _) ht_w
          _ = t.snd ≫ (comp ≫ pullback.snd _ _) := Category.assoc _ _ _
          _ = t.snd ≫ _ :=
              congrArg (t.snd ≫ ·) (simplicialUndercategoryRelativeComparison_snd _ _ _)
      have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (f ≫ p) t.pt z).val) heq
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h1
      exact h1
    have h1_fst : (simplicialUndercategoryHomEquiv f₀' t.pt (t.fst ≫ pullback.fst _ _)).val ≫
        pullback.fst q s =
        simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 t.pt) ≫ extC := by
      have heq : (t.fst ≫ pullback.fst _ _) ≫
          simplicialUndercategoryChange (r := f₀) f₀' (𝟙 K) (pullback.fst q s) (by simp [hf₀]) =
          t.snd ≫ simplicialUndercategoryChange (r := f₀) f (simplicialJoinInl K Δ[0]) (𝟙 C)
            (by simp [f₀]) :=
        calc (t.fst ≫ pullback.fst _ _) ≫ _
            = t.fst ≫ (pullback.fst _ _ ≫ _) := Category.assoc _ _ _
          _ = t.fst ≫ (botMap ≫ pullback.fst _ _) :=
              congrArg (t.fst ≫ ·) (pullback.lift_fst _ _ _).symm
          _ = (t.fst ≫ botMap) ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
          _ = (t.snd ≫ comp) ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst _ _) ht_w
          _ = t.snd ≫ (comp ≫ pullback.fst _ _) := Category.assoc _ _ _
          _ = t.snd ≫ _ :=
              congrArg (t.snd ≫ ·) (simplicialUndercategoryRelativeComparison_fst _ _ _)
      have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv f₀ t.pt z).val) heq
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h1
      exact h1
    have hCE' : extC ≫ q = extE' ≫ s := by
      calc extC ≫ q = extC ≫ p ≫ r := by rw [w]
        _ = (extC ≫ p) ≫ r := (Category.assoc _ _ _).symm
        _ = ((simplicialUndercategoryHomEquiv (f' ≫ p') t.pt (t.fst ≫ pullback.snd _ _)).val ≫
              pullback.fst r s) ≫ r := by rw [← h1_snd]
        _ = extE' ≫ s := by rw [Category.assoc, pullback.condition, Category.assoc]
    let liftExt : simplicialJoin (simplicialJoin K Δ[0]) t.pt ⟶ C' :=
      pullback.lift extC extE' hCE'
    have hlift_inl : simplicialJoinInl (simplicialJoin K Δ[0]) t.pt ≫ liftExt = f' := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        exact (simplicialUndercategoryHomEquiv f t.pt t.snd).property
      · rw [Category.assoc, pullback.lift_snd]
        simp only [extE', ← Category.assoc]
        rw [(simplicialUndercategoryHomEquiv (f' ≫ p') t.pt (t.fst ≫ pullback.snd _ _)).property,
          Category.assoc, hf'p'snd]
    let l : t.pt ⟶ simplicialUndercategory f' :=
      (simplicialUndercategoryHomEquiv f' t.pt).symm ⟨liftExt, hlift_inl⟩
    refine ⟨l, ?_, ?_, ?_⟩
    · change l ≫ comp' = t.fst
      apply pullback.hom_ext
      · rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst]
        apply (simplicialUndercategoryHomEquiv f₀' t.pt).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
        simp only [l, Equiv.apply_symm_apply]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          exact h1_fst.symm
        · rw [Category.assoc, pullback.lift_snd]
          have hcond := congrArg (fun z ↦
            (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f' ≫ p') t.pt z).val)
            (congrArg (t.fst ≫ ·) (pullback.condition (f :=
              simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f' ≫ p')
                (simplicialJoinInl K Δ[0] ≫ f') (𝟙 K) p' (by simp))
              (g := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f' ≫ p')
                (f' ≫ p') (simplicialJoinInl K Δ[0]) (𝟙 D') (by rw [Category.comp_id]))))
          rw [← Category.assoc t.fst (pullback.fst _ _), simplicialUndercategoryHomEquiv_change,
            ← Category.assoc t.fst (pullback.snd _ _), simplicialUndercategoryHomEquiv_change] at hcond
          simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp,
            D', Category.comp_id] at hcond
          calc simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 t.pt) ≫ extE'
              = (simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 t.pt) ≫
                  (simplicialUndercategoryHomEquiv (f' ≫ p') t.pt (t.fst ≫ pullback.snd _ _)).val) ≫
                  pullback.snd r s := (Category.assoc _ _ _).symm
            _ = ((simplicialUndercategoryHomEquiv f₀' t.pt (t.fst ≫ pullback.fst _ _)).val ≫ p') ≫
                  pullback.snd r s := by rw [← hcond]
            _ = _ := by rw [Category.assoc, baseChangeMap_snd]
      · rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd]
        apply (simplicialUndercategoryHomEquiv (f' ≫ p') t.pt).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change]
        simp only [l, Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, pullback.lift_fst]
          exact h1_snd.symm
        · rw [Category.assoc, baseChangeMap_snd, pullback.lift_snd]
    · change l ≫ topMap = t.snd
      apply (simplicialUndercategoryHomEquiv f t.pt).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change]
      simp only [l, liftExt, Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, pullback.lift_fst]
      rfl
    · intro m hm₁ hm₂
      change m ≫ comp' = t.fst at hm₁
      change m ≫ topMap = t.snd at hm₂
      apply (simplicialUndercategoryHomEquiv f' t.pt).injective
      apply Subtype.ext
      simp only [l, Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        have h := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv f t.pt z).val) hm₂
        simpa only [topMap, simplicialUndercategoryHomEquiv_change, ← prod_id,
          CategoryTheory.Functor.map_id, Category.id_comp] using h
      · rw [pullback.lift_snd]
        have h := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (f' ≫ p') t.pt z).val)
          (congrArg (· ≫ pullback.snd _ _) hm₁)
        simp only [Category.assoc, comp', simplicialUndercategoryRelativeComparison_snd,
          simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp] at h
        calc (simplicialUndercategoryHomEquiv f' t.pt m).val ≫ pullback.snd q s
            = ((simplicialUndercategoryHomEquiv f' t.pt m).val ≫ p') ≫ pullback.snd r s := by
              rw [Category.assoc, baseChangeMap_snd]
          _ = extE' := by rw [h]
  rw [IsRelativeColimit, trivialKanFibrations_eq_rlp_monomorphisms] at hf ⊢
  exact (monomorphisms SSet.{u}).rlp.of_isPullback hpb.flip hf

/-- Base-change stability for relative initiality (the `K = ∅` case of
`isRelativeColimit_pullback_of_isRelativeColimit`). -/
theorem isRelativeInitial_pullback_of_isRelativeInitial {C D E E' : SSet.{u}}
    {p : C ⟶ D} {q : C ⟶ E} {r : D ⟶ E} (w : p ≫ r = q) (s : E' ⟶ E)
    (c' : (pullback q s) _⦋0⦌)
    (hc : IsRelativeInitial p ((pullback.fst q s).app (op ⦋0⦌) c')) :
    IsRelativeInitial (baseChangeMap w s) c' := by
  rw [isRelativeInitial_iff_isRelativeColimit_empty] at hc ⊢
  have hcomp : ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
      pt c') ≫ pullback.fst q s =
      (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
        pt ((pullback.fst q s).app (op ⦋0⦌) c') := by
    rw [Category.assoc, SSet.const_comp]
  exact isRelativeColimit_pullback_of_isRelativeColimit w s _ (hcomp.symm ▸ hc)

/-! ### Section 2: HTT Lemma 4.3.1.13 -/

/-- The postcomposition `(D_{d/})_{id_d/} ⟶ D_{d/}` induced by `π_d : D_{d/} ⟶ D` is a
trivial Kan fibration when `D` is a quasicategory, because under the cone-vertex isomorphism it
corresponds to restricting along the right-anodyne inclusion `inr : Δ[0] ⟶ Δ[0] ⋆ Δ[0]`. -/
private theorem trivialKanFibrations_pointUndercategoryId_postcomp {D : SSet.{u}} [D.Quasicategory]
    (d : D _⦋0⦌) :
    trivialKanFibrations
      (simplicialUndercategoryChange (r := pt d)
        (pt (simplicialUndercategoryIdVertex d)) (𝟙 Δ[0])
        (simplicialUndercategoryProjection (pt d))
        (by rw [Category.id_comp, SSet.const_comp, simplicialUndercategoryProjection_app_idVertex])) := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D := SSet.const d
  have hfinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ f = pt d := SSet.comp_const _ _
  have hfinr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ f = pt d := SSet.comp_const _ _
  let eIso : simplicialUndercategory f ≅
      simplicialUndercategory (pt (simplicialUndercategoryIdVertex d)) :=
    (simplicialUndercategoryConeVertexIso f).trans (eqToIso (by
      have hV : ∀ {g₁ g₂ : (Δ[0] : SSet.{u}) ⟶ D} (hg : g₁ = g₂)
          (h1 : simplicialJoinInl Δ[0] Δ[0] ≫ f = g₁)
          (h2 : simplicialJoinInl Δ[0] Δ[0] ≫ f = g₂),
          simplicialUndercategory (pt ((simplicialUndercategoryVertexEquiv g₁).symm ⟨f, h1⟩)) =
            simplicialUndercategory (pt ((simplicialUndercategoryVertexEquiv g₂).symm ⟨f, h2⟩)) := by
        rintro g₁ _ rfl h1 h2
        rfl
      exact hV hfinl rfl hfinl))
  have hsq : eIso.hom ≫ simplicialUndercategoryChange (r := pt d)
      (pt (simplicialUndercategoryIdVertex d)) (𝟙 Δ[0])
      (simplicialUndercategoryProjection (pt d))
      (by rw [Category.id_comp, SSet.const_comp, simplicialUndercategoryProjection_app_idVertex]) =
      simplicialUndercategoryChange (r := pt d) f
        (simplicialJoinInr Δ[0] Δ[0]) (𝟙 D) (by rw [Category.comp_id, hfinr]) := by
    let U := simplicialUndercategory f
    apply (simplicialUndercategoryHomEquiv (pt d) U).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change_id,
      Category.comp_id, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have hproj := simplicialUndercategoryProjection_homEquiv (pt d)
      (simplicialUndercategoryHomEquiv (pt (simplicialUndercategoryIdVertex d)) U eIso.hom).val
    rw [hproj]
    have heIso_val : (simplicialUndercategoryHomEquiv (pt (simplicialUndercategoryIdVertex d))
        U eIso.hom).val =
        (simplicialUndercategoryHomEquiv (pt d) (simplicialJoin Δ[0] U)).symm
          ⟨(simplicialJoinAssocIso Δ[0] Δ[0] U).inv ≫
            (simplicialUndercategoryHomEquiv f U (𝟙 U)).val, by
            rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc,
              (simplicialUndercategoryHomEquiv f U (𝟙 U)).property, hfinl]⟩ := by
      have hcast : ∀ {g₁ g₂ : (Δ[0] : SSet.{u}) ⟶ D} (hg : g₁ = g₂)
          (h1 : simplicialJoinInl Δ[0] Δ[0] ≫ f = g₁)
          (h2 : simplicialJoinInl Δ[0] Δ[0] ≫ f = g₂)
          (z : U ⟶ simplicialUndercategory (pt ((simplicialUndercategoryVertexEquiv g₁).symm ⟨f, h1⟩))),
          (simplicialUndercategoryHomEquiv g₂ (simplicialJoin Δ[0] U)
            (simplicialUndercategoryHomEquiv (pt ((simplicialUndercategoryVertexEquiv g₂).symm ⟨f, h2⟩)) U
              (z ≫ (eqToIso (by cases hg; rfl)).hom)).val).val =
          (simplicialUndercategoryHomEquiv g₁ (simplicialJoin Δ[0] U)
            (simplicialUndercategoryHomEquiv (pt ((simplicialUndercategoryVertexEquiv g₁).symm ⟨f, h1⟩)) U
              z).val).val := by
        rintro g₁ _ rfl h1 h2 z
        simp
      apply (simplicialUndercategoryHomEquiv (pt d) (simplicialJoin Δ[0] U)).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply]
      change (simplicialUndercategoryHomEquiv (pt d) (simplicialJoin Δ[0] U)
        (simplicialUndercategoryHomEquiv (pt ((simplicialUndercategoryVertexEquiv (pt d)).symm ⟨f, hfinl⟩)) U
          ((simplicialUndercategoryConeVertexIso f).hom ≫ (eqToIso _).hom)).val).val = _
      rw [hcast hfinl rfl hfinl]
      simp only [simplicialUndercategoryConeVertexIso, U, Equiv.apply_symm_apply]
    rw [heIso_val, Equiv.apply_symm_apply, ← Category.assoc]
    have h2 : simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin Δ[0] U) ≫
        (simplicialJoinAssocIso Δ[0] Δ[0] U).inv =
        simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] Δ[0] ×ₘ 𝟙 U) := by
      rw [Iso.comp_inv_eq]
      exact (mapInr_simplicialJoinAssocIso_hom Δ[0] Δ[0] U).symm
    rw [h2]
  have hRA : IsRightAnodyne (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point Δ[0])
  have htriv := trivialKanFibrations_simplicialUndercategoryRestrict
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) hRA f
  let arrIso : Arrow.mk (simplicialUndercategoryChange (r := simplicialJoinInr Δ[0] Δ[0] ≫ f) f
      (simplicialJoinInr Δ[0] Δ[0]) (𝟙 D) (by simp)) ≅
    Arrow.mk (simplicialUndercategoryChange (r := pt d)
      (pt (simplicialUndercategoryIdVertex d)) (𝟙 Δ[0])
      (simplicialUndercategoryProjection (pt d))
      (by rw [Category.id_comp, SSet.const_comp, simplicialUndercategoryProjection_app_idVertex])) :=
    Arrow.isoMk eIso (eqToIso (congrArg simplicialUndercategory hfinr)) (by
      dsimp only [Arrow.mk_hom]
      have hchg : ∀ {g : (Δ[0] : SSet.{u}) ⟶ D} (hg : simplicialJoinInr Δ[0] Δ[0] ≫ f = g),
          simplicialUndercategoryChange (r := simplicialJoinInr Δ[0] Δ[0] ≫ f) f
            (simplicialJoinInr Δ[0] Δ[0]) (𝟙 D) (by simp) ≫
              (eqToIso (congrArg simplicialUndercategory hg)).hom =
          simplicialUndercategoryChange (r := g) f (simplicialJoinInr Δ[0] Δ[0]) (𝟙 D)
            (by rw [Category.comp_id, hg]) := by
        rintro _ rfl
        exact Category.comp_id _
      rw [hchg hfinr, hsq])
  exact (trivialKanFibrations.arrow_mk_iso_iff arrIso).1 htriv

/-- **HTT Lemma 4.3.1.13** (strong initiality formulation). Let `p : C ⟶ D` be an inner
fibration of ∞-categories and `c` a vertex of `C` with `d = p(c)`. Then `c` is a `p`-initial
object of `C` if and only if `(c, id_d)` is an initial object of `C ×_D D_{d/}`. -/
theorem isRelativeInitial_iff_isInitial_pullback_undercategory {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p] (c : C _⦋0⦌) :
    IsRelativeInitial p c ↔
      LeanFormalizations.Quasicategories.IsInitial
        (pullback p (simplicialUndercategoryProjection
          (SSet.const (p.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ D)))
        (relativeInitialTargetVertex p c) := by
  let d := p.app (op ⦋0⦌) c
  let Dd := simplicialUndercategory (pt d)
  let πd := simplicialUndercategoryProjection (pt d)
  let P := pullback p πd
  let x : P _⦋0⦌ := relativeInitialTargetVertex p c
  have : Dd.Quasicategory := quasicategory_simplicialUndercategory (pt d)
  have : InnerFibration (pullback.snd p πd) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback p πd) inferInstance
  have : P.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p πd)
  -- `φ' = relativeInitialComparison p c : C_{c/} ⟶ P` is a left fibration.
  have hφ' : IsLeftFibration (relativeInitialComparison p c) := by
    let e₀ := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})
    let f : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C := e₀.inv ≫ pt c
    let f₀ : (⊥_ SSet.{u}) ⟶ C := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ f
    let eC : simplicialUndercategory f ≅ simplicialUndercategory (pt c) :=
      { hom := simplicialUndercategoryChange (r := pt c) f e₀.hom (𝟙 C) (by simp [f])
        inv := simplicialUndercategoryChange (r := f) (pt c) e₀.inv (𝟙 C) (by simp [f])
        hom_inv_id :=
          (undercategoryChange_comp _ _ _ _ _ _ _).trans
            ((undercategoryChange_congr e₀.inv_hom_id (Category.comp_id _)).trans
              (undercategoryChange_id f))
        inv_hom_id :=
          (undercategoryChange_comp _ _ _ _ _ _ _).trans
            ((undercategoryChange_congr e₀.hom_inv_id (Category.comp_id _)).trans
              (undercategoryChange_id (pt c))) }
    let eD : simplicialUndercategory (f ≫ p) ≅ Dd :=
      { hom := simplicialUndercategoryChange (r := pt d) (f ≫ p) e₀.hom (𝟙 D)
          (by simp [f, d, SSet.const_comp])
        inv := simplicialUndercategoryChange (r := f ≫ p) (pt d) e₀.inv (𝟙 D)
          (by simp [f, d, SSet.const_comp])
        hom_inv_id :=
          (undercategoryChange_comp _ _ _ _ _ _ _).trans
            ((undercategoryChange_congr e₀.inv_hom_id (Category.comp_id _)).trans
              (undercategoryChange_id (f ≫ p)))
        inv_hom_id :=
          (undercategoryChange_comp _ _ _ _ _ _ _).trans
            ((undercategoryChange_congr e₀.hom_inv_id (Category.comp_id _)).trans
              (undercategoryChange_id (pt d))) }
    let : IsIso (simplicialUndercategoryProjection f₀) :=
      isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u})) f₀
    let : IsIso (simplicialUndercategoryProjection (f₀ ≫ p)) :=
      isIso_simplicialUndercategoryProjection_of_isInitial (initialIsInitial (C := SSet.{u}))
        (f₀ ≫ p)
    let eBase : relativeSimplicialUndercategory (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) f p ≅ P :=
      pullbackMapIso _ _ _ _ (asIso (simplicialUndercategoryProjection f₀)) eD
        (asIso (simplicialUndercategoryProjection (f₀ ≫ p)))
        (simplicialUndercategoryChange_projection _ _ _ _)
        (by
          change simplicialUndercategoryChange (r := f₀ ≫ p) (f ≫ p) (simplicialJoinInl _ _) (𝟙 D)
              (by simp [f₀]) ≫ simplicialUndercategoryProjection (f₀ ≫ p) =
            eD.hom ≫ πd
          rw [simplicialUndercategoryChange_projection, simplicialUndercategoryChange_projection])
    have hsq : simplicialUndercategoryRelativeComparison (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) f p ≫
        eBase.hom = eC.hom ≫ relativeInitialComparison p c := by
      apply pullback.hom_ext
      · simp only [eBase, pullbackMapIso, Category.assoc, pullback.lift_fst, πd, d,
          relativeInitialComparison_fst, asIso_hom]
        rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst,
          simplicialUndercategoryChange_projection, simplicialUndercategoryChange_projection]
      · simp only [eBase, pullbackMapIso, Category.assoc, pullback.lift_snd, πd, d,
          relativeInitialComparison_snd]
        rw [← Category.assoc, simplicialUndercategoryRelativeComparison_snd]
        dsimp only [eC, eD]
        exact (undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
            (undercategoryChange_comp _ _ _ _ _ _ _).symm)
    intro n i hi
    have hL := isLeftFibration_simplicialUndercategoryRelativeComparison
      (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) f p n i hi
    exact (HasLiftingProperty.iff_of_arrow_iso_right _ (Arrow.isoMk eC eBase hsq.symm)).1 hL
  -- `φ = simplicialUndercategoryProjection (pt x) : P_{x/} ⟶ P` is a left fibration.
  have hφ : IsLeftFibration (simplicialUndercategoryProjection (pt x)) :=
    isLeftFibration_simplicialUndercategoryProjection (pt x)
  -- `ψ : P_{x/} ⟶ C_{c/}` is a pullback of `(D_{d/})_{id_d/} ⟶ D_{d/}`, hence a trivial Kan
  -- fibration and a categorical equivalence.
  have hx_fst : pt x ≫ pullback.fst p πd = pt c := by
    dsimp only [pt]
    rw [SSet.const_comp, relativeInitialTargetVertex_fst]
  have hx_snd : pt x ≫ pullback.snd p πd = pt (simplicialUndercategoryIdVertex d) := by
    dsimp only [pt]
    rw [SSet.const_comp, relativeInitialTargetVertex_snd]
  let ψ : simplicialUndercategory (pt x) ⟶ simplicialUndercategory (pt c) :=
    simplicialUndercategoryChange (pt x) (𝟙 Δ[0]) (pullback.fst p πd)
      (by rw [Category.id_comp, hx_fst])
  have hψ_triv : trivialKanFibrations ψ := by
    let eU := simplicialUndercategoryPullbackIso (IsPullback.of_hasPullback p πd) (pt x)
    have htriv_id := trivialKanFibrations_pointUndercategoryId_postcomp d
    have htriv_pb : trivialKanFibrations
        (pullback.fst
          (simplicialUndercategoryChange (r := pt x ≫ pullback.fst p πd ≫ p)
            (pt x ≫ pullback.fst p πd) (𝟙 Δ[0]) p (by simp))
          (simplicialUndercategoryChange (r := pt x ≫ pullback.fst p πd ≫ p)
            (pt x ≫ pullback.snd p πd) (𝟙 Δ[0]) πd (by simp [pullback.condition]))) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv_id ⊢
      refine (monomorphisms SSet.{u}).rlp.of_isPullback
        (IsPullback.of_hasPullback _ _).flip ?_
      have hfst_d : pt x ≫ pullback.fst p πd ≫ p = pt d := by
        rw [← Category.assoc, hx_fst]
        exact SSet.const_comp c p
      have hIsoSq : ∀ {g₁ g₂ : (Δ[0] : SSet.{u}) ⟶ Dd} {h₁ h₂ : (Δ[0] : SSet.{u}) ⟶ D}
          (hg : g₁ = g₂) (hh : h₁ = h₂)
          (hw₁ : 𝟙 Δ[0] ≫ g₁ ≫ πd = h₁) (hw₂ : 𝟙 Δ[0] ≫ g₂ ≫ πd = h₂),
          simplicialUndercategoryChange g₁ (𝟙 Δ[0]) πd hw₁ ≫
            (eqToIso (congrArg simplicialUndercategory hh)).hom =
            (eqToIso (congrArg simplicialUndercategory hg)).hom ≫
              simplicialUndercategoryChange g₂ (𝟙 Δ[0]) πd hw₂ := by
        rintro g₁ _ h₁ _ rfl rfl hw₁ hw₂
        simp
      let arrIso : Arrow.mk (simplicialUndercategoryChange (r := pt x ≫ pullback.fst p πd ≫ p)
          (pt x ≫ pullback.snd p πd) (𝟙 Δ[0]) πd (by simp [pullback.condition])) ≅
        Arrow.mk (simplicialUndercategoryChange (r := pt d)
          (pt (simplicialUndercategoryIdVertex d)) (𝟙 Δ[0]) πd
          (by rw [Category.id_comp, SSet.const_comp, simplicialUndercategoryProjection_app_idVertex])) :=
        Arrow.isoMk (eqToIso (congrArg simplicialUndercategory hx_snd))
          (eqToIso (congrArg simplicialUndercategory hfst_d))
          (hIsoSq hx_snd hfst_d _ _).symm
      exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff arrIso).2 htriv_id
    have hIsoSq2 : ∀ {g : (Δ[0] : SSet.{u}) ⟶ C} (hg : pt x ≫ pullback.fst p πd = g)
        (hw : 𝟙 Δ[0] ≫ pt x ≫ pullback.fst p πd = g),
        simplicialUndercategoryChange (r := pt x ≫ pullback.fst p πd) (pt x) (𝟙 Δ[0])
          (pullback.fst p πd) (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hg)).hom =
        simplicialUndercategoryChange (r := g) (pt x) (𝟙 Δ[0]) (pullback.fst p πd) hw := by
      rintro _ rfl hw
      exact Category.comp_id _
    let arrIso : Arrow.mk ψ ≅ Arrow.mk (pullback.fst
        (simplicialUndercategoryChange (r := pt x ≫ pullback.fst p πd ≫ p)
          (pt x ≫ pullback.fst p πd) (𝟙 Δ[0]) p (by simp))
        (simplicialUndercategoryChange (r := pt x ≫ pullback.fst p πd ≫ p)
          (pt x ≫ pullback.snd p πd) (𝟙 Δ[0]) πd (by simp [pullback.condition]))) :=
      Arrow.isoMk eU (eqToIso (congrArg simplicialUndercategory hx_fst)).symm (by
        dsimp only [Arrow.mk_hom]
        rw [simplicialUndercategoryPullbackIso_hom_fst, ← Iso.comp_inv_eq]
        simpa only [Iso.symm_inv] using hIsoSq2 hx_fst _)
    exact (trivialKanFibrations.arrow_mk_iso_iff arrIso).2 htriv_pb
  -- Construct an explicit section `sec : C_{c/} ⟶ P_{x/}` of `ψ` satisfying
  -- `sec ≫ proj_{P_{x/}} = relativeInitialComparison p c`.
  let U := simplicialUndercategory (pt c)
  let t0 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[0] :=
    stdSimplex.isTerminalObj₀.from _
  have ht0_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ t0 = 𝟙 Δ[0] :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have ht0_inr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ t0 = 𝟙 Δ[0] :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let zC : simplicialJoin (Δ[0] : SSet.{u}) U ⟶ C :=
    (simplicialUndercategoryHomEquiv (pt c) U (𝟙 U)).val
  have hzC : simplicialJoinInl (Δ[0] : SSet.{u}) U ≫ zC = pt c :=
    (simplicialUndercategoryHomEquiv (pt c) U (𝟙 U)).property
  let zD : simplicialJoin (Δ[0] : SSet.{u}) U ⟶ Dd :=
    (simplicialUndercategoryHomEquiv (pt d) (simplicialJoin Δ[0] U)).symm
      ⟨(simplicialJoinAssocIso Δ[0] Δ[0] U).inv ≫
        simplicialJoinBifunctor.map (t0 ×ₘ 𝟙 U) ≫ zC ≫ p, by
        rw [← Category.assoc, inl_simplicialJoinAssocIso_inv, Category.assoc,
          ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[0]) U),
          simplicialJoinInl_naturality, Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
          ht0_inl, Category.id_comp, ← Category.assoc, hzC]
        exact SSet.const_comp c p⟩
  have hzD_proj : zD ≫ πd = zC ≫ p := by
    rw [simplicialUndercategoryProjection_homEquiv]
    simp only [zD, Equiv.apply_symm_apply]
    have h2 : simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin Δ[0] U) ≫
        (simplicialJoinAssocIso Δ[0] Δ[0] U).inv =
        simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] Δ[0] ×ₘ 𝟙 U) := by
      rw [Iso.comp_inv_eq]
      exact (mapInr_simplicialJoinAssocIso_hom Δ[0] Δ[0] U).symm
    rw [← Category.assoc, h2, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
      ht0_inr, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hzD_inl : simplicialJoinInl (Δ[0] : SSet.{u}) U ≫ zD =
      pt (simplicialUndercategoryIdVertex d) := by
    apply (simplicialUndercategoryHomEquiv (pt d) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv,
      simplicialUndercategoryIdVertex, Equiv.apply_symm_apply]
    simp only [Equiv.apply_symm_apply]
    rw [← Category.assoc, ← inl_simplicialJoinAssocIso_hom, Category.assoc (simplicialJoinInl _ _),
      Iso.hom_inv_id, Category.comp_id, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), hzC]
    change t0 ≫ pt c ≫ p = SSet.const d
    dsimp only [pt]
    rw [SSet.const_comp, SSet.comp_const]
  let zP : simplicialJoin (Δ[0] : SSet.{u}) U ⟶ P := pullback.lift zC zD hzD_proj.symm
  let sec : U ⟶ simplicialUndercategory (pt x) :=
    (simplicialUndercategoryHomEquiv (pt x) U).symm ⟨zP, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hzC, hx_fst]
      · rw [Category.assoc, pullback.lift_snd, hzD_inl, hx_snd]⟩
  have hsec_ψ : sec ≫ ψ = 𝟙 U := by
    apply (simplicialUndercategoryHomEquiv (pt c) U).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change]
    simp only [sec, Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, zP, pullback.lift_fst]
    rfl
  have hsec_φ : sec ≫ simplicialUndercategoryProjection (pt x) =
      relativeInitialComparison p c := by
    apply pullback.hom_ext
    · rw [Category.assoc, relativeInitialComparison_fst,
        ← Category.assoc, simplicialUndercategoryProjection_homEquiv]
      simp only [sec, Equiv.apply_symm_apply, zP, Category.assoc, pullback.lift_fst]
      exact (simplicialUndercategoryProjection_homEquiv (pt c) (𝟙 U)).symm.trans
        (Category.id_comp _)
    · rw [Category.assoc, relativeInitialComparison_snd,
        ← Category.assoc, simplicialUndercategoryProjection_homEquiv]
      simp only [sec, Equiv.apply_symm_apply, zP, Category.assoc, pullback.lift_snd]
      apply (simplicialUndercategoryHomEquiv (pt d) U).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change_id]
      simp only [zD, Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      have h1 : simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ simplicialJoinInr Δ[0] U) ≫
          (simplicialJoinAssocIso Δ[0] Δ[0] U).inv =
          simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 U) := by
        rw [Iso.comp_inv_eq]
        exact (mapInl_simplicialJoinAssocIso_hom Δ[0] Δ[0] U).symm
      rw [← Category.assoc, h1, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
        ht0_inl, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hψ_eq : SSet.categoricalEquivalences ψ := by
    have hmem : (monomorphisms SSet.{u}).rlp ψ := by
      rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
    rw [← SSet.categoricalFibrations_inf_categoricalEquivalences] at hmem
    exact hmem.2
  have hsec_eq : SSet.categoricalEquivalences sec :=
    SSet.categoricalEquivalences.of_postcomp sec ψ hψ_eq
      (hsec_ψ ▸ SSet.categoricalEquivalences.id_mem U)
  rw [IsRelativeInitial, isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]
  exact trivialKanFibrations_iff_of_comp_categoricalEquivalence hsec_φ hsec_eq hφ hφ'

/-- The identity vertex `id_d` is strongly initial in the point undercategory `D_{d/}` of an
∞-category `D` (immediate from Lemma 4.3.1.13 at `p = 𝟙 D`). -/
theorem isInitial_simplicialUndercategoryIdVertex {D : SSet.{u}} [D.Quasicategory] (d : D _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial
      (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))
      (simplicialUndercategoryIdVertex d) := by
  have hRel : IsRelativeInitial (𝟙 D) d := by
    rw [IsRelativeInitial, trivialKanFibrations_eq_rlp_monomorphisms]
    have hIso : IsIso (relativeInitialComparison (𝟙 D) d) := by
      have h1 : relativeInitialComparison (𝟙 D) d ≫ pullback.snd (𝟙 D) _ =
          𝟙 (simplicialUndercategory (pt d)) := by
        rw [relativeInitialComparison_snd]
        apply (simplicialUndercategoryHomEquiv (pt d) _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change_id]
        simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      have : IsIso (relativeInitialComparison (𝟙 D) d ≫ pullback.snd (𝟙 D)
          (simplicialUndercategoryProjection (pt ((𝟙 D : D ⟶ D).app (op ⦋0⦌) d)))) := by
        rw [h1]; infer_instance
      exact IsIso.of_isIso_comp_right (relativeInitialComparison (𝟙 D) d) (pullback.snd (𝟙 D) _)
    exact MorphismProperty.of_isIso _ _
  have : InnerFibration (𝟙 D) := (SSet.innerFibration_iff (𝟙 D)).2 (MorphismProperty.of_isIso _ _)
  have hInit := (isRelativeInitial_iff_isInitial_pullback_undercategory (𝟙 D) d).1 hRel
  let e : pullback (𝟙 D)
        (simplicialUndercategoryProjection (pt ((𝟙 D : D ⟶ D).app (op ⦋0⦌) d))) ≅
      simplicialUndercategory (pt d) :=
    asIso (pullback.snd (𝟙 D)
      (simplicialUndercategoryProjection (pt ((𝟙 D : D ⟶ D).app (op ⦋0⦌) d))))
  have hmap : e.hom.app (op ⦋0⦌) (relativeInitialTargetVertex (𝟙 D) d) =
      simplicialUndercategoryIdVertex d :=
    relativeInitialTargetVertex_snd (𝟙 D) d
  exact hmap ▸ isInitial_of_iso e hInit

/-- **HTT Lemma 4.3.1.13** (H-initiality formulation). -/
theorem isRelativeInitial_iff_isHInitial_pullback_undercategory {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p] (c : C _⦋0⦌) :
    IsRelativeInitial p c ↔ SimplicialMap.IsHInitial (relativeInitialTargetVertex p c) := by
  let d := p.app (op ⦋0⦌) c
  let πd := simplicialUndercategoryProjection (pt d)
  have : (simplicialUndercategory (pt d)).Quasicategory :=
    quasicategory_simplicialUndercategory (pt d)
  have : InnerFibration (pullback.snd p πd) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback p πd) inferInstance
  have : (pullback p πd).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p πd)
  exact (isRelativeInitial_iff_isInitial_pullback_undercategory p c).trans
    (SimplicialMap.isHInitial_iff_isInitial _).symm

/-! ### Section 3: Undercategory Cartesian fibrations and HTT Proposition 4.3.1.14 -/

/-- `∂Δ[0]` is initial in `SSet`. -/
private def isInitial_boundaryZero : IsInitial (∂Δ[0] : SSet.{u}) := by
  rw [boundary_zero]
  exact Subcomplex.isInitialBot

/-- The canonical isomorphism `Δ[0] ≅ Λ[1, 1]` via the vertex `1` (`δ 0`). -/
private def hornOneOneIsoPoint : (Δ[0] : SSet.{u}) ≅ (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}) where
  hom := horn.ι (Fin.last (0 + 1)) 0 (by decide)
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply horn.hom_ext
    intro j hj
    obtain rfl : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (horn.ι (Fin.last (0 + 1)) 0 (by decide) ≫
      stdSimplex.isTerminalObj₀.from _ ≫ horn.ι (Fin.last (0 + 1)) 0 (by decide)) =
      SSet.yonedaEquiv (horn.ι (Fin.last (0 + 1)) 0 (by decide))
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (horn.ι (Fin.last (0 + 1)) 0 (by decide) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      Category.id_comp]

private theorem hornOneOneIsoPoint_hom_ι :
    hornOneOneIsoPoint.{u}.hom ≫ Λ[0 + 1, Fin.last (0 + 1)].ι = stdSimplex.δ (0 : Fin 2) :=
  horn.ι_ι _ _ _

/-- The postcomposition map `C_{f₀/} ⟶ E_{(f₀ ≫ q)/}` induced by an inner fibration `q : C ⟶ E`
is an inner fibration. -/
theorem innerFibration_simplicialUndercategoryPostcomp {K C E : SSet.{u}}
    (f₀ : K ⟶ C) (q : C ⟶ E) [InnerFibration q] :
    InnerFibration (simplicialUndercategoryPostcomp f₀ q) := by
  let k := (⊥ : K.Subcomplex).ι
  let : Mono k := inferInstanceAs (Mono (⊥ : K.Subcomplex).ι)
  let g₀ := k ≫ f₀
  let : IsIso (simplicialUndercategoryProjection g₀) :=
    isIso_simplicialUndercategoryProjection_of_isInitial Subcomplex.isInitialBot g₀
  let : IsIso (simplicialUndercategoryProjection (g₀ ≫ q)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial Subcomplex.isInitialBot (g₀ ≫ q)
  have hcomp : simplicialUndercategoryPostcomp f₀ q =
      simplicialUndercategoryRelativeComparison k f₀ q ≫ pullback.snd _ _ :=
    (simplicialUndercategoryRelativeComparison_snd k f₀ q).symm
  rw [hcomp]
  have hL : InnerFibration (simplicialUndercategoryRelativeComparison k f₀ q) :=
    ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ isLeftFibration_simplicialUndercategoryRelativeComparison k f₀ q _ i hi⟩
  have hR : InnerFibration
      (pullback.snd
        (simplicialUndercategoryChange (r := k ≫ f₀ ≫ q) (k ≫ f₀) (𝟙 _) q (by simp))
        (simplicialUndercategoryChange (r := k ≫ f₀ ≫ q) (f₀ ≫ q) k (𝟙 E) (by simp))) := by
    have hq' : InnerFibration
        (simplicialUndercategoryChange (r := k ≫ f₀ ≫ q) (k ≫ f₀) (𝟙 _) q (by simp)) := by
      let arrIso : Arrow.mk (simplicialUndercategoryChange (r := k ≫ f₀ ≫ q) (k ≫ f₀) (𝟙 _) q
          (by simp)) ≅ Arrow.mk q :=
        Arrow.isoMk (asIso (simplicialUndercategoryProjection g₀))
          (asIso (simplicialUndercategoryProjection (g₀ ≫ q)))
          (by
            dsimp only [Arrow.mk_hom, asIso_hom]
            exact (simplicialUndercategoryChange_projection _ _ _ _).symm)
      exact (SSet.innerFibration_iff _).2
        ((SSet.innerFibrations.arrow_mk_iso_iff arrIso).2 ((SSet.innerFibration_iff q).1 inferInstance))
    exact innerFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq'
  exact innerFibration_comp _ _

/-- Lifting a last outer horn `Λ[n+1, n+1] ⟶ Δ[n+1]` (for any `n : ℕ`, including `n = 0`)
against `simplicialUndercategoryPostcomp f₀ q` once the projection to `C` has been lifted to
`g : Δ[n+1] ⟶ C` with `q`-Cartesian final edge. Uses HTT Proposition 3.1.1.11. -/
private theorem exists_lift_simplicialUndercategoryPostcomp_of_marked {K C E : SSet.{u}}
    (f₀ : K ⟶ C) {q : C ⟶ E} (hq : IsCartesianFibration q) (n : ℕ)
    (t : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ simplicialUndercategory f₀)
    (b : Δ[n + 1] ⟶ simplicialUndercategory (f₀ ≫ q))
    (g : Δ[n + 1] ⟶ C)
    (htb : t ≫ simplicialUndercategoryPostcomp f₀ q = Λ[n + 1, Fin.last (n + 1)].ι ≫ b)
    (htg : t ≫ simplicialUndercategoryProjection f₀ = Λ[n + 1, Fin.last (n + 1)].ι ≫ g)
    (hgq : g ≫ q = b ≫ simplicialUndercategoryProjection (f₀ ≫ q))
    (hg_cart : IsCartesianEdge q (MarkedSSet.finalEdge n ≫ g)) :
    ∃ l : Δ[n + 1] ⟶ simplicialUndercategory f₀,
      Λ[n + 1, Fin.last (n + 1)].ι ≫ l = t ∧
      l ≫ simplicialUndercategoryPostcomp f₀ q = b ∧
      l ≫ simplicialUndercategoryProjection f₀ = g := by
  let : InnerFibration q := hq.innerFibration
  have htriv : trivialKanFibrations
      (simplicialOvercategoryRelativeComparison (MarkedSSet.lastHornInclusion n).hom g q) := by
    refine MarkedSSet.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne
      (MarkedSSet.markedAnodyne_lastHornInclusion n) q g ?_
    rintro e (he | ⟨v, rfl⟩)
    · rw [Set.mem_singleton_iff.1 he]
      exact hg_cart
    · rw [SSet.const_comp]
      exact hq.isCartesianEdge_const _
  let j := (⊥ : K.Subcomplex).ι
  let : Mono j := inferInstanceAs (Mono (⊥ : K.Subcomplex).ι)
  have hLift : HasLiftingProperty j
      (simplicialOvercategoryRelativeComparison (MarkedSSet.lastHornInclusion n).hom g q) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
    exact htriv j inferInstance
  let eL := simplicialJoinLeftUnitIso (Subcomplex.isInitialBot (X := K)) (Δ[n + 1] : SSet.{u})
  let x : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ simplicialOvercategory g :=
    (simplicialOvercategoryHomEquiv g ((⊥ : K.Subcomplex) : SSet.{u})).symm ⟨eL.inv ≫ g, by
      rw [← simplicialJoinLeftUnitIso_hom (Subcomplex.isInitialBot (X := K)) (Δ[n + 1] : SSet.{u}),
        ← Category.assoc, eL.hom_inv_id, Category.id_comp]⟩
  let y₁ : K ⟶ simplicialOvercategory ((MarkedSSet.lastHornInclusion n).hom ≫ g) :=
    (simplicialOvercategoryHomEquiv ((MarkedSSet.lastHornInclusion n).hom ≫ g) K).symm
      ⟨(simplicialUndercategoryHomEquiv f₀ _ t).val, by
        rw [← simplicialUndercategoryProjection_homEquiv, htg]; rfl⟩
  let y₂ : K ⟶ simplicialOvercategory (g ≫ q) :=
    (simplicialOvercategoryHomEquiv (g ≫ q) K).symm
      ⟨(simplicialUndercategoryHomEquiv (f₀ ≫ q) _ b).val, by
        rw [← simplicialUndercategoryProjection_homEquiv, hgq]⟩
  let y : K ⟶ relativeSimplicialOvercategory (MarkedSSet.lastHornInclusion n).hom g q :=
    pullback.lift y₁ y₂ (by
      apply (simplicialOvercategoryHomEquiv _ K).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict]
      simp only [y₁, y₂, Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (f₀ ≫ q) _ z).val) htb
      rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_naturality] at h1
      exact h1)
  have sq : CommSq x j
      (simplicialOvercategoryRelativeComparison (MarkedSSet.lastHornInclusion n).hom g q) y :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨m⟩ := (hLift.sq_hasLift sq).exists_lift
  let M : simplicialJoin K Δ[n + 1] ⟶ C := (simplicialOvercategoryHomEquiv g K m.l).val
  have hM_inr : simplicialJoinInr K Δ[n + 1] ≫ M = g :=
    (simplicialOvercategoryHomEquiv g K m.l).property
  have hM_horn : simplicialJoinBifunctor.map (𝟙 K ×ₘ Λ[n + 1, Fin.last (n + 1)].ι) ≫ M =
      (simplicialUndercategoryHomEquiv f₀ _ t).val := by
    have h1 := congrArg (· ≫ pullback.fst _ _) m.fac_right
    rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst] at h1
    dsimp only [y] at h1
    rw [pullback.lift_fst] at h1
    have h2 := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv _ K z).val) h1
    rw [simplicialOvercategoryHomEquiv_restrict] at h2
    exact h2.trans (congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ K).apply_symm_apply _))
  have hM_base : M ≫ q = (simplicialUndercategoryHomEquiv (f₀ ≫ q) _ b).val := by
    have h1 := congrArg (· ≫ pullback.snd _ _) m.fac_right
    rw [Category.assoc, simplicialOvercategoryRelativeComparison_snd] at h1
    dsimp only [y] at h1
    rw [pullback.lift_snd] at h1
    have h2 := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv _ K z).val) h1
    rw [simplicialOvercategoryHomEquiv_postcomp] at h2
    simpa only [y₂, Equiv.apply_symm_apply] using h2
  have hM_inl : simplicialJoinInl K Δ[n + 1] ≫ M = f₀ := by
    have hnat := simplicialJoinInl_naturality (𝟙 K) Λ[n + 1, Fin.last (n + 1)].ι
    rw [Category.id_comp] at hnat
    rw [← hnat, Category.assoc, hM_horn]
    exact (simplicialUndercategoryHomEquiv f₀ _ t).property
  let l : Δ[n + 1] ⟶ simplicialUndercategory f₀ :=
    (simplicialUndercategoryHomEquiv f₀ Δ[n + 1]).symm ⟨M, hM_inl⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv f₀ _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    simpa only [l, Equiv.apply_symm_apply] using hM_horn
  · apply (simplicialUndercategoryHomEquiv (f₀ ≫ q) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp]
    simpa only [l, Equiv.apply_symm_apply] using hM_base
  · rw [simplicialUndercategoryProjection_homEquiv]
    simpa only [l, Equiv.apply_symm_apply] using hM_inr

/-- For a Cartesian fibration `q : C ⟶ E` and diagram `f₀ : K ⟶ C`, any edge of `C_{f₀/}` whose
projection to `C` is `q`-Cartesian is Cartesian for `C_{f₀/} ⟶ E_{(f₀ ≫ q)/}`. -/
theorem isCartesianEdge_simplicialUndercategoryPostcomp_of_isCartesianEdge {K C E : SSet.{u}}
    (f₀ : K ⟶ C) {q : C ⟶ E} (hq : IsCartesianFibration q)
    (u : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory f₀)
    (hu : IsCartesianEdge q (u ≫ simplicialUndercategoryProjection f₀)) :
    IsCartesianEdge (simplicialUndercategoryPostcomp f₀ q) u := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n t b sq ht
  have sqC : CommSq (t ≫ simplicialUndercategoryProjection f₀)
      (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι q
      (b ≫ simplicialUndercategoryProjection (f₀ ≫ q)) := ⟨by
    rw [Category.assoc, ← simplicialUndercategoryChange_projection f₀ (𝟙 K) q (Category.id_comp _),
      ← Category.assoc, sq.w, Category.assoc]⟩
  have htC : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
      (t ≫ simplicialUndercategoryProjection f₀) = u ≫ simplicialUndercategoryProjection f₀ := by
    rw [← Category.assoc, ht]
  obtain ⟨g⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn q _).1 hu n sqC htC).exists_lift
  have hg_cart : IsCartesianEdge q (MarkedSSet.finalEdge (0 + n + 1) ≫ g.l) := by
    have hfe : MarkedSSet.finalEdge.{u} (0 + n + 1) =
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
          (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι := by
      rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion]
    rw [hfe, Category.assoc, g.fac_left, htC]
    exact hu
  obtain ⟨l, hl₁, hl₂, _⟩ := exists_lift_simplicialUndercategoryPostcomp_of_marked f₀ hq (0 + n + 1)
    t b g.l sq.w g.fac_left.symm g.fac_right hg_cart
  exact CommSq.HasLift.mk' ⟨l, hl₁, hl₂⟩

/-- Existence of a Cartesian lift in `C_{f₀/} ⟶ E_{(f₀ ≫ q)/}` whose projection to `C` is
`q`-Cartesian. -/
private theorem exists_isCartesianEdge_simplicialUndercategoryPostcomp {K C E : SSet.{u}}
    (f₀ : K ⟶ C) {q : C ⟶ E} (hq : IsCartesianFibration q)
    (y : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory f₀)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (f₀ ≫ q))
    (he : y ≫ simplicialUndercategoryPostcomp f₀ q = stdSimplex.δ (0 : Fin 2) ≫ e) :
    ∃ u : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory f₀,
      stdSimplex.δ (0 : Fin 2) ≫ u = y ∧
      u ≫ simplicialUndercategoryPostcomp f₀ q = e ∧
      IsCartesianEdge (simplicialUndercategoryPostcomp f₀ q) u ∧
      IsCartesianEdge q (u ≫ simplicialUndercategoryProjection f₀) := by
  obtain ⟨g, hgy, hge, hg⟩ := hq.2 (e ≫ simplicialUndercategoryProjection (f₀ ≫ q))
    (y ≫ simplicialUndercategoryProjection f₀) (by
      rw [Category.assoc, ← simplicialUndercategoryChange_projection f₀ (𝟙 K) q (Category.id_comp _),
        ← Category.assoc, he, Category.assoc])
  let t : (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}) ⟶ simplicialUndercategory f₀ :=
    hornOneOneIsoPoint.inv ≫ y
  have htb : t ≫ simplicialUndercategoryPostcomp f₀ q = Λ[0 + 1, Fin.last (0 + 1)].ι ≫ e := by
    rw [Category.assoc, he, ← hornOneOneIsoPoint_hom_ι, ← Category.assoc,
      Iso.inv_hom_id_assoc]
  have htg : t ≫ simplicialUndercategoryProjection f₀ = Λ[0 + 1, Fin.last (0 + 1)].ι ≫ g := by
    rw [Category.assoc, ← hgy, ← hornOneOneIsoPoint_hom_ι, ← Category.assoc,
      Iso.inv_hom_id_assoc]
  have hfe0 : MarkedSSet.finalEdge.{u} 0 = 𝟙 _ := by
    rw [MarkedSSet.finalEdge, ← stdSimplex.map_id]
    congr 1
    decide
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_lift_simplicialUndercategoryPostcomp_of_marked f₀ hq 0
    t e g htb htg hge (by rw [hfe0, Category.id_comp]; exact hg)
  have huy : stdSimplex.δ (0 : Fin 2) ≫ u = y := by
    rw [← hornOneOneIsoPoint_hom_ι, Category.assoc, hu₁, Iso.hom_inv_id_assoc]
  exact ⟨u, huy, hu₂,
    isCartesianEdge_simplicialUndercategoryPostcomp_of_isCartesianEdge f₀ hq u (hu₃.symm ▸ hg),
    hu₃.symm ▸ hg⟩

/-- For a Cartesian fibration `q : C ⟶ E` and diagram `f₀ : K ⟶ C`, the induced functor
`C_{f₀/} ⟶ E_{(f₀ ≫ q)/}` is a Cartesian fibration. -/
theorem isCartesianFibration_simplicialUndercategoryPostcomp {K C E : SSet.{u}}
    (f₀ : K ⟶ C) {q : C ⟶ E} (hq : IsCartesianFibration q) :
    IsCartesianFibration (simplicialUndercategoryPostcomp f₀ q) := by
  let : InnerFibration q := hq.innerFibration
  refine ⟨innerFibration_simplicialUndercategoryPostcomp f₀ q, fun e y he ↦ ?_⟩
  obtain ⟨u, huy, hue, hu, _⟩ := exists_isCartesianEdge_simplicialUndercategoryPostcomp f₀ hq y e he
  exact ⟨u, huy, hue, hu⟩

/-- An edge of `C_{f₀/}` is Cartesian for `C_{f₀/} ⟶ E_{(f₀ ≫ q)/}` if and only if its
projection to `C` is `q`-Cartesian. -/
theorem isCartesianEdge_simplicialUndercategoryPostcomp_iff {K C E : SSet.{u}}
    (f₀ : K ⟶ C) {q : C ⟶ E} (hq : IsCartesianFibration q)
    (u : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory f₀) :
    IsCartesianEdge (simplicialUndercategoryPostcomp f₀ q) u ↔
      IsCartesianEdge q (u ≫ simplicialUndercategoryProjection f₀) := by
  refine ⟨fun hu ↦ ?_, isCartesianEdge_simplicialUndercategoryPostcomp_of_isCartesianEdge f₀ hq u⟩
  have hP := isCartesianFibration_simplicialUndercategoryPostcomp f₀ hq
  exact hP.isCartesianEdge_comp_of_forall_exists hq
    (simplicialUndercategoryChange_projection f₀ (𝟙 K) q (by simp)).symm
    (fun y e he ↦ exists_isCartesianEdge_simplicialUndercategoryPostcomp f₀ hq y e he) hu

/-- Lifting a last outer horn `Λ[n+1, n+1] ⟶ Δ[n+1]` (for any `n : ℕ`, including `n = 0`)
against `D_{d/} ⟶ E_{e/}` for an arbitrary inner fibration `r : D ⟶ E` once the projection to
`D` has been lifted to `g : Δ[n+1] ⟶ D` with `r`-Cartesian final edge. Uses
`JoinLiftingProblem.hasLift_of_isCartesianEdge` with `m = 0` (`∂Δ[0] ⟶ Δ[0]`). -/
private theorem exists_lift_pointUndercategoryPostcomp_of_lastHorn {D E : SSet.{u}}
    (r : D ⟶ E) [InnerFibration r] (d : D _⦋0⦌) (n : ℕ)
    (t : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ simplicialUndercategory (pt d))
    (b : Δ[n + 1] ⟶ simplicialUndercategory (pt (r.app (op ⦋0⦌) d)))
    (g : Δ[n + 1] ⟶ D)
    (htb : t ≫ simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r
      (by rw [Category.id_comp, SSet.const_comp]) = Λ[n + 1, Fin.last (n + 1)].ι ≫ b)
    (htg : t ≫ simplicialUndercategoryProjection (pt d) =
      Λ[n + 1, Fin.last (n + 1)].ι ≫ g)
    (hgr : g ≫ r = b ≫ simplicialUndercategoryProjection (pt (r.app (op ⦋0⦌) d)))
    (hg_cart : IsCartesianEdge r (MarkedSSet.finalEdge n ≫ g)) :
    ∃ l : Δ[n + 1] ⟶ simplicialUndercategory (pt d),
      Λ[n + 1, Fin.last (n + 1)].ι ≫ l = t ∧
      l ≫ simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r
        (by rw [Category.id_comp, SSet.const_comp]) = b ∧
      l ≫ simplicialUndercategoryProjection (pt d) = g := by
  let eL := simplicialJoinLeftUnitIso isInitial_boundaryZero (Δ[n + 1] : SSet.{u})
  let eLA := simplicialJoinLeftUnitIso isInitial_boundaryZero
    (Λ[n + 1, Fin.last (n + 1)] : SSet.{u})
  let P : JoinLiftingProblem (∂Δ[0]).ι (Λ[n + 1, Fin.last (n + 1)]).ι r :=
    { left := eL.inv ≫ g
      right := (simplicialUndercategoryHomEquiv (pt d) _ t).val
      base := (simplicialUndercategoryHomEquiv (pt (r.app (op ⦋0⦌) d)) _ b).val
      w := by
        apply (cancel_epi eLA.hom).1
        rw [simplicialJoinLeftUnitIso_hom, ← Category.assoc, simplicialJoinInr_naturality,
          Category.id_comp, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
          ← simplicialJoinLeftUnitIso_hom isInitial_boundaryZero (Δ[n + 1] : SSet.{u}),
          ← Category.assoc eL.hom, eL.hom_inv_id, Category.id_comp,
          ← simplicialUndercategoryProjection_homEquiv, htg]
      w_left := by
        apply (cancel_epi eL.hom).1
        rw [simplicialJoinLeftUnitIso_hom, ← Category.assoc, simplicialJoinInr_naturality,
          Category.id_comp, ← simplicialUndercategoryProjection_homEquiv,
          ← simplicialJoinLeftUnitIso_hom isInitial_boundaryZero (Δ[n + 1] : SSet.{u}),
          ← Category.assoc eL.hom, eL.hom_inv_id_assoc, hgr]
      w_right := by
        have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ _ z).val) htb
        rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h1
        exact h1.symm }
  have hP_cart : IsCartesianEdge r
      (MarkedSSet.finalEdge n ≫ simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1] ≫ P.left) := by
    change IsCartesianEdge r
      (MarkedSSet.finalEdge n ≫ simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1] ≫ eL.inv ≫ g)
    rw [← simplicialJoinLeftUnitIso_hom isInitial_boundaryZero (Δ[n + 1] : SSet.{u}),
      ← Category.assoc eL.hom, eL.hom_inv_id, Category.id_comp]
    exact hg_cart
  obtain ⟨M, hM_left, hM_right, hM_base⟩ := P.hasLift_of_isCartesianEdge hP_cart
  have hM_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n + 1] ≫ M = pt d := by
    have hnat := simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) Λ[n + 1, Fin.last (n + 1)].ι
    rw [Category.id_comp] at hnat
    rw [← hnat, Category.assoc, hM_right]
    exact (simplicialUndercategoryHomEquiv (pt d) _ t).property
  let l : Δ[n + 1] ⟶ simplicialUndercategory (pt d) :=
    (simplicialUndercategoryHomEquiv (pt d) Δ[n + 1]).symm ⟨M, hM_inl⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv (pt d) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    simpa only [l, Equiv.apply_symm_apply] using hM_right
  · apply (simplicialUndercategoryHomEquiv (pt (r.app (op ⦋0⦌) d)) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    simpa only [l, Equiv.apply_symm_apply] using hM_base
  · rw [simplicialUndercategoryProjection_homEquiv]
    have hnat := simplicialJoinInr_naturality (∂Δ[0]).ι (𝟙 (Δ[n + 1] : SSet.{u}))
    rw [Category.id_comp] at hnat
    simp only [l, Equiv.apply_symm_apply]
    rw [← hnat, Category.assoc, hM_left]
    change simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1] ≫ eL.inv ≫ g = g
    rw [← simplicialJoinLeftUnitIso_hom isInitial_boundaryZero (Δ[n + 1] : SSet.{u}),
      ← Category.assoc eL.hom, eL.hom_inv_id, Category.id_comp]

/-- The functor `φ : C ×_D D_{d/} ⟶ E_{e/}` in the proof of HTT Proposition 4.3.1.14 is a
Cartesian fibration. -/
private theorem isCartesianFibration_pullback_undercategory {C D E : SSet.{u}}
    {p : C ⟶ D} {q : C ⟶ E} {r : D ⟶ E} (w : p ≫ r = q)
    [InnerFibration p] [InnerFibration r] (hq : IsCartesianFibration q)
    (hpres : ∀ u : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge q u → IsCartesianEdge r (u ≫ p))
    (c : C _⦋0⦌) :
    IsCartesianFibration
      (pullback.snd p (simplicialUndercategoryProjection
        (pt (p.app (op ⦋0⦌) c))) ≫
        simplicialUndercategoryChange (r := pt (q.app (op ⦋0⦌) c))
          (pt (p.app (op ⦋0⦌) c)) (𝟙 Δ[0]) r
          (by rw [Category.id_comp, SSet.const_comp, ← ConcreteCategory.comp_apply,
            ← NatTrans.comp_app, w])) := by
  let d := p.app (op ⦋0⦌) c
  let e := q.app (op ⦋0⦌) c
  have hrd : r.app (op ⦋0⦌) d = e := by
    change (p ≫ r).app (op ⦋0⦌) c = q.app (op ⦋0⦌) c
    rw [w]
  let πd := simplicialUndercategoryProjection (pt d)
  let πe := simplicialUndercategoryProjection (pt e)
  let r_d : simplicialUndercategory (pt d) ⟶ simplicialUndercategory (pt e) :=
    simplicialUndercategoryChange (r := pt e) (pt d) (𝟙 Δ[0]) r
      (by rw [Category.id_comp, SSet.const_comp, hrd])
  let P := pullback p πd
  let φ : P ⟶ simplicialUndercategory (pt e) := pullback.snd p πd ≫ r_d
  have hInner_snd : InnerFibration (pullback.snd p πd) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback p πd) inferInstance
  have hInner_rd : InnerFibration r_d := by
    have h1 := innerFibration_simplicialUndercategoryPostcomp (pt d) r
    have heq : pt d ≫ r = pt e := by rw [pt, SSet.const_comp, hrd]
    have hIsoSq : ∀ {g : (Δ[0] : SSet.{u}) ⟶ E} (hg : pt d ≫ r = g)
        (hw : 𝟙 Δ[0] ≫ pt d ≫ r = g),
        simplicialUndercategoryPostcomp (pt d) r ≫
          (eqToIso (congrArg simplicialUndercategory hg)).hom =
          simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r hw := by
      rintro _ rfl hw
      exact Category.comp_id _
    let arrIso : Arrow.mk (simplicialUndercategoryPostcomp (pt d) r) ≅ Arrow.mk r_d :=
      Arrow.isoMk (Iso.refl _) (eqToIso (congrArg simplicialUndercategory heq)) (by
        dsimp only [Arrow.mk_hom, Iso.refl_hom]
        rw [Category.id_comp]
        exact (hIsoSq heq _).symm)
    exact (SSet.innerFibration_iff _).2
      ((SSet.innerFibrations.arrow_mk_iso_iff arrIso).1 ((SSet.innerFibration_iff _).1 h1))
  have hInner_φ : InnerFibration φ := innerFibration_comp _ _
  have hCastRd : ∀ {e₁ e₂ : E _⦋0⦌} (he : e₁ = e₂)
      (hw₁ : 𝟙 Δ[0] ≫ pt d ≫ r = pt e₁) (hw₂ : 𝟙 Δ[0] ≫ pt d ≫ r = pt e₂),
      simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r hw₁ ≫
        (eqToIso (congrArg (fun x ↦ simplicialUndercategory (pt x)) he)).hom =
        simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r hw₂ := by
    rintro e₁ _ rfl hw₁ hw₂
    exact Category.comp_id _
  have hCastProj : ∀ {e₁ e₂ : E _⦋0⦌} (he : e₁ = e₂),
      (eqToIso (congrArg (fun x ↦ simplicialUndercategory (pt x)) he)).hom ≫
        simplicialUndercategoryProjection (pt e₂) =
        simplicialUndercategoryProjection (pt e₁) := by
    rintro e₁ _ rfl
    exact Category.id_comp _
  -- Special edges (whose image in `C` is `q`-Cartesian) are `φ`-Cartesian.
  have hSpecial : ∀ u : (Δ[1] : SSet.{u}) ⟶ P,
      IsCartesianEdge q (u ≫ pullback.fst p πd) → IsCartesianEdge φ u := by
    intro u hu
    rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
    intro n t b sq ht
    have hφ_proj : φ ≫ πe = pullback.fst p πd ≫ q := by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
        ← pullback.condition, Category.assoc, w]
    have sqC : CommSq (t ≫ pullback.fst p πd) (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι q
        (b ≫ πe) := ⟨by
      rw [Category.assoc, ← hφ_proj, ← Category.assoc, sq.w, Category.assoc]⟩
    have htC : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
        (t ≫ pullback.fst p πd) = u ≫ pullback.fst p πd := by
      rw [← Category.assoc, ht]
    obtain ⟨τ⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn q _).1 hu n sqC htC).exists_lift
    have hτ_cart : IsCartesianEdge r (MarkedSSet.finalEdge (0 + n + 1) ≫ (τ.l ≫ p)) := by
      have hfe : MarkedSSet.finalEdge.{u} (0 + n + 1) =
          LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
            (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι :=
        (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion n).symm
      rw [hfe, Category.assoc, ← Category.assoc Λ[0 + n + 2, Fin.last (0 + n + 2)].ι,
        τ.fac_left, ← Category.assoc, htC]
      exact hpres _ hu
    let b' : Δ[0 + n + 2] ⟶ simplicialUndercategory (pt (r.app (op ⦋0⦌) d)) :=
      b ≫ (eqToIso (congrArg (fun x ↦ simplicialUndercategory (pt x)) hrd)).inv
    have htb : (t ≫ pullback.snd p πd) ≫ simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r
        (by rw [Category.id_comp, SSet.const_comp]) =
        Λ[0 + n + 2, Fin.last (0 + n + 2)].ι ≫ b' := by
      rw [← hCastRd hrd.symm (by rw [Category.id_comp, SSet.const_comp, hrd])
        (by rw [Category.id_comp, SSet.const_comp]), ← Category.assoc]
      change (t ≫ φ) ≫ (eqToIso (congrArg (fun x ↦ simplicialUndercategory (pt x)) hrd)).inv = _
      rw [sq.w, Category.assoc]
    have htg : (t ≫ pullback.snd p πd) ≫ πd = Λ[0 + n + 2, Fin.last (0 + n + 2)].ι ≫ (τ.l ≫ p) := by
      calc (t ≫ pullback.snd p πd) ≫ πd
          = (t ≫ pullback.fst p πd) ≫ p := by
            rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        _ = (Λ[0 + n + 2, Fin.last (0 + n + 2)].ι ≫ τ.l) ≫ p :=
            congrArg (· ≫ p) τ.fac_left.symm
        _ = Λ[0 + n + 2, Fin.last (0 + n + 2)].ι ≫ (τ.l ≫ p) := Category.assoc _ _ _
    have hgr : (τ.l ≫ p) ≫ r = b' ≫ simplicialUndercategoryProjection (pt (r.app (op ⦋0⦌) d)) := by
      rw [Category.assoc, w, τ.fac_right]
      change b ≫ πe = b ≫ (eqToIso (congrArg (fun x ↦ simplicialUndercategory (pt x)) hrd.symm)).hom ≫ _
      rw [hCastProj hrd.symm]
    obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := exists_lift_pointUndercategoryPostcomp_of_lastHorn r d (0 + n + 1)
      (t ≫ pullback.snd p πd) b' (τ.l ≫ p) htb htg hgr hτ_cart
    let l : Δ[0 + n + 2] ⟶ P := pullback.lift τ.l θ hθ₃.symm
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, τ.fac_left]
      · rw [Category.assoc, pullback.lift_snd, hθ₁]
    · change pullback.lift τ.l θ hθ₃.symm ≫ pullback.snd p πd ≫ r_d = b
      rw [pullback.lift_snd_assoc]
      change θ ≫ simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r _ = b
      rw [← hCastRd hrd (by rw [Category.id_comp, SSet.const_comp])
        (by rw [Category.id_comp, SSet.const_comp, hrd]), ← Category.assoc, hθ₂]
      simp [b']
  refine ⟨hInner_φ, fun f x hx ↦ ?_⟩
  have hφ_proj : φ ≫ πe = pullback.fst p πd ≫ q := by
    rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
      ← pullback.condition, Category.assoc, w]
  obtain ⟨g, hgx, hgf, hg⟩ := hq.2 (f ≫ πe) (x ≫ pullback.fst p πd) (by
    rw [Category.assoc, ← hφ_proj, ← Category.assoc, hx, Category.assoc])
  let t : (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}) ⟶ simplicialUndercategory (pt d) :=
    hornOneOneIsoPoint.inv ≫ x ≫ pullback.snd p πd
  let f' : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (pt (r.app (op ⦋0⦌) d)) :=
    f ≫ (eqToIso (congrArg (fun x ↦ simplicialUndercategory (pt x)) hrd)).inv
  have htb : t ≫ simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r
      (by rw [Category.id_comp, SSet.const_comp]) =
      Λ[0 + 1, Fin.last (0 + 1)].ι ≫ f' := by
    rw [← hCastRd hrd.symm (by rw [Category.id_comp, SSet.const_comp, hrd])
      (by rw [Category.id_comp, SSet.const_comp]), ← Category.assoc]
    change (hornOneOneIsoPoint.inv ≫ x ≫ φ) ≫
      (eqToIso (congrArg (fun x ↦ simplicialUndercategory (pt x)) hrd)).inv = _
    rw [hx, ← hornOneOneIsoPoint_hom_ι, Category.assoc hornOneOneIsoPoint.hom,
      Iso.inv_hom_id_assoc, Category.assoc]
  have htg : t ≫ πd = Λ[0 + 1, Fin.last (0 + 1)].ι ≫ (g ≫ p) := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc x, ← hgx,
      ← Category.assoc, ← hornOneOneIsoPoint_hom_ι, Category.assoc hornOneOneIsoPoint.hom,
      Iso.inv_hom_id_assoc, Category.assoc]
  have hgr : (g ≫ p) ≫ r = f' ≫ simplicialUndercategoryProjection (pt (r.app (op ⦋0⦌) d)) := by
    rw [Category.assoc, w, hgf]
    change f ≫ πe = f ≫ (eqToIso (congrArg (fun x ↦ simplicialUndercategory (pt x)) hrd.symm)).hom ≫ _
    rw [hCastProj hrd.symm]
  have hfe0 : MarkedSSet.finalEdge.{u} 0 = 𝟙 _ := by
    rw [MarkedSSet.finalEdge, ← stdSimplex.map_id]
    congr 1
    decide
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := exists_lift_pointUndercategoryPostcomp_of_lastHorn r d 0
    t f' (g ≫ p) htb htg hgr
    (by rw [hfe0, Category.id_comp]; exact hpres g hg)
  let u : (Δ[1] : SSet.{u}) ⟶ P := pullback.lift g θ hθ₃.symm
  refine ⟨u, ?_, ?_, hSpecial u (by rw [pullback.lift_fst]; exact hg)⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hgx]
    · rw [Category.assoc, pullback.lift_snd, ← hornOneOneIsoPoint_hom_ι, Category.assoc, hθ₁]
      simp [t]
      rfl
  · change pullback.lift g θ hθ₃.symm ≫ pullback.snd p πd ≫ r_d = f
    rw [pullback.lift_snd_assoc]
    change θ ≫ simplicialUndercategoryChange (pt d) (𝟙 Δ[0]) r _ = f
    rw [← hCastRd hrd (by rw [Category.id_comp, SSet.const_comp])
      (by rw [Category.id_comp, SSet.const_comp, hrd]), ← Category.assoc, hθ₂]
    simp [f']

/-- **HTT Proposition 4.3.1.14**. Given a commutative triangle of ∞-categories `p ≫ r = q` where
`p` and `r` are inner fibrations, `q` is a Cartesian fibration, and `p` carries `q`-Cartesian
morphisms to `r`-Cartesian morphisms: if `c` is a `p_e`-initial object of the fiber `C_e` over
`e = q(c)`, then `c` is a `p`-initial object of `C`. -/
theorem isRelativeInitial_of_fiber_isRelativeInitial {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {p : C ⟶ D} {q : C ⟶ E} {r : D ⟶ E} (w : p ≫ r = q)
    [InnerFibration p] [InnerFibration r] (hq : IsCartesianFibration q)
    (hpres : ∀ u : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge q u → IsCartesianEdge r (u ≫ p))
    (c : C _⦋0⦌)
    (hc : IsRelativeInitial (baseChangeMap w (SSet.const (q.app (op ⦋0⦌) c)))
      (strictFiberVertex q c rfl)) :
    IsRelativeInitial p c := by
  let d := p.app (op ⦋0⦌) c
  let e := q.app (op ⦋0⦌) c
  have hrd : r.app (op ⦋0⦌) d = e := by
    change (p ≫ r).app (op ⦋0⦌) c = q.app (op ⦋0⦌) c
    rw [w]
  let Ce := pullback q (pt e)
  let De := pullback r (pt e)
  let pe : Ce ⟶ De := baseChangeMap w (pt e)
  let ce : Ce _⦋0⦌ := strictFiberVertex q c rfl
  let de : De _⦋0⦌ := pe.app (op ⦋0⦌) ce
  have : InnerFibration (pullback.snd q (pt e)) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback q _) hq.innerFibration
  have : InnerFibration (pullback.snd r (pt e)) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback r _) inferInstance
  have : Ce.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd q _)
  have : De.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd r _)
  have : InnerFibration pe :=
    innerFibration_of_isPullback (isPullback_baseChangeMap w (pt e)) inferInstance
  -- Step 1: By Lemma 4.3.1.13 on `pe`, `(ce, id_{de})` is initial in `Ce ×_{De} (De)_{de/}`.
  have hInit_e : LeanFormalizations.Quasicategories.IsInitial
      (pullback pe (simplicialUndercategoryProjection (pt de)))
      (relativeInitialTargetVertex pe ce) :=
    (isRelativeInitial_iff_isInitial_pullback_undercategory pe ce).1 hc
  -- Step 2: Set up `φ : C ×_D D_{d/} ⟶ E_{e/}` and identify its strict fiber over `id_e` with
  -- `Ce ×_{De} (De)_{de/}`.
  let πd := simplicialUndercategoryProjection (pt d)
  let r_d : simplicialUndercategory (pt d) ⟶ simplicialUndercategory (pt e) :=
    simplicialUndercategoryChange (r := pt e) (pt d) (𝟙 Δ[0]) r
      (by rw [Category.id_comp, SSet.const_comp, hrd])
  let P := pullback p πd
  let φ : P ⟶ simplicialUndercategory (pt e) := pullback.snd p πd ≫ r_d
  have hφ_cart : IsCartesianFibration φ := isCartesianFibration_pullback_undercategory w hq hpres c
  have : (simplicialUndercategory (pt e)).Quasicategory :=
    quasicategory_simplicialUndercategory (pt e)
  let x : P _⦋0⦌ := relativeInitialTargetVertex p c
  have hφx : φ.app (op ⦋0⦌) x = simplicialUndercategoryIdVertex e := by
    change r_d.app (op ⦋0⦌) ((pullback.snd p πd).app (op ⦋0⦌) x) =
      simplicialUndercategoryIdVertex e
    rw [relativeInitialTargetVertex_snd]
    apply (simplicialUndercategoryVertexEquiv (pt e)).injective
    apply Subtype.ext
    rw [← simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv,
      ← simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
    have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (pt e) Δ[0] z).val)
      (SSet.const_comp (X := Δ[0]) (simplicialUndercategoryIdVertex d) r_d)
    rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp] at h1
    rw [← h1, simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv,
      simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv,
      simplicialUndercategoryIdVertex, simplicialUndercategoryIdVertex,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, SSet.const_comp, hrd]
  -- Identify `Ce ×_{De} (De)_{de/} ≅ pullback φ (pt (φ.app _ x))`.
  have hce_const : pt ce = pullback.lift (pt c) (𝟙 Δ[0])
      (by rw [Category.id_comp, SSet.const_comp]) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  have hde_fst : pt de ≫ pullback.fst r (pt e) = pt d := by
    dsimp only [pt]
    rw [SSet.const_comp]
    congr 1
    change (pe ≫ pullback.fst r (pt e)).app (op ⦋0⦌) ce = p.app (op ⦋0⦌) c
    rw [baseChangeMap_fst]
    change p.app (op ⦋0⦌) ((pullback.fst q (pt e)).app (op ⦋0⦌) ce) = p.app (op ⦋0⦌) c
    have hce_fst : (pullback.fst q (pt e)).app (op ⦋0⦌) ce = c := by
      have h1 : pt ce ≫ pullback.fst q (pt e) = pt c := by
        rw [hce_const, pullback.lift_fst]
      have h2 := congrArg SSet.yonedaEquiv h1
      simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using h2
    rw [hce_fst]
  let Pe := pullback pe (simplicialUndercategoryProjection (pt de))
  let Fib := pullback φ (pt (φ.app (op ⦋0⦌) x))
  let toP : Pe ⟶ P := pullback.lift
    (pullback.fst _ _ ≫ pullback.fst q (pt e))
    (pullback.snd _ _ ≫ simplicialUndercategoryChange (r := pt d) (pt de) (𝟙 Δ[0])
      (pullback.fst r (pt e)) (by rw [Category.id_comp, hde_fst]))
    (by
      rw [Category.assoc (pullback.snd _ _), simplicialUndercategoryChange_projection,
        ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc, Category.assoc,
        baseChangeMap_fst])
  have htoP_φ : toP ≫ φ = stdSimplex.isTerminalObj₀.from Pe ≫ pt (φ.app (op ⦋0⦌) x) := by
    rw [hφx]
    dsimp only [pt]
    rw [SSet.comp_const]
    change (pullback.lift _ _ _ ≫ pullback.snd p πd) ≫ r_d = SSet.const _
    rw [pullback.lift_snd, Category.assoc]
    apply (simplicialUndercategoryHomEquiv (pt e) Pe).injective
    apply Subtype.ext
    rw [← Category.assoc, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.id_comp, Category.assoc, pullback.condition]
    have hconst : (simplicialUndercategoryHomEquiv (pt e) Pe
        (SSet.const (simplicialUndercategoryIdVertex e))).val = SSet.const e := by
      have h1 := simplicialUndercategoryHomEquiv_naturality (pt e)
        (stdSimplex.isTerminalObj₀.from Pe) (pt (simplicialUndercategoryIdVertex e))
      rw [SSet.comp_const] at h1
      rw [h1, simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv, simplicialUndercategoryIdVertex,
        Equiv.apply_symm_apply, SSet.comp_const]
    rw [hconst, ← Category.assoc, SSet.comp_const]
  let isoHom : Pe ⟶ Fib := pullback.lift toP (stdSimplex.isTerminalObj₀.from Pe) htoP_φ
  have hFib_φ : pullback.fst φ (pt (φ.app (op ⦋0⦌) x)) ≫ φ =
      pullback.snd φ (pt (φ.app (op ⦋0⦌) x)) ≫ pt (simplicialUndercategoryIdVertex e) := by
    have hcond := pullback.condition (f := φ) (g := pt (φ.app (op ⦋0⦌) x))
    have hpt : pt (φ.app (op ⦋0⦌) x) = pt (simplicialUndercategoryIdVertex e) := congrArg pt hφx
    exact hcond.trans (by rw [hpt])
  let fromDe : Fib ⟶ simplicialUndercategory (pt de) := by
    let uD : simplicialJoin Δ[0] Fib ⟶ D :=
      (simplicialUndercategoryHomEquiv (pt d) Fib
        (pullback.fst φ _ ≫ pullback.snd p πd)).val
    have huD_r : uD ≫ r = stdSimplex.isTerminalObj₀.from _ ≫ pt e := by
      have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (pt e) Fib z).val) hFib_φ
      rw [show pullback.fst φ (pt (φ.app (op ⦋0⦌) x)) ≫ φ =
          (pullback.fst φ (pt (φ.app (op ⦋0⦌) x)) ≫ pullback.snd p πd) ≫ r_d from
        (Category.assoc _ _ _).symm, simplicialUndercategoryHomEquiv_change, ← prod_id,
        CategoryTheory.Functor.map_id, Category.id_comp] at h1
      rw [h1, simplicialUndercategoryHomEquiv_naturality,
        simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv, simplicialUndercategoryIdVertex,
        Equiv.apply_symm_apply, SSet.comp_const, SSet.comp_const]
    let uDe : simplicialJoin Δ[0] Fib ⟶ De :=
      pullback.lift uD (stdSimplex.isTerminalObj₀.from _) huD_r
    refine (simplicialUndercategoryHomEquiv (pt de) Fib).symm ⟨uDe, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hde_fst]
      exact (simplicialUndercategoryHomEquiv (pt d) Fib _).property
    · rw [Category.assoc, pullback.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hFib_q : (pullback.fst φ _ ≫ pullback.fst p πd) ≫ q =
      stdSimplex.isTerminalObj₀.from Fib ≫ pt e := by
    rw [← w, ← Category.assoc, Category.assoc (pullback.fst φ _), pullback.condition,
      ← Category.assoc, simplicialUndercategoryProjection_homEquiv]
    have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (pt e) Fib z).val) hFib_φ
    rw [show pullback.fst φ (pt (φ.app (op ⦋0⦌) x)) ≫ φ =
        (pullback.fst φ (pt (φ.app (op ⦋0⦌) x)) ≫ pullback.snd p πd) ≫ r_d from
      (Category.assoc _ _ _).symm, simplicialUndercategoryHomEquiv_change, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp] at h1
    rw [Category.assoc, h1, simplicialUndercategoryHomEquiv_naturality,
      simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv, simplicialUndercategoryIdVertex,
      Equiv.apply_symm_apply, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  let fromCe : Fib ⟶ Ce := pullback.lift (pullback.fst φ _ ≫ pullback.fst p πd)
    (stdSimplex.isTerminalObj₀.from Fib) hFib_q
  let isoInv : Fib ⟶ Pe := pullback.lift fromCe fromDe (by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst, Category.assoc,
        ← Category.assoc fromDe, simplicialUndercategoryProjection_homEquiv]
      simp only [fromCe, fromDe, Equiv.apply_symm_apply, pullback.lift_fst_assoc, Category.assoc,
        pullback.lift_fst]
      rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition]
    · rw [Category.assoc, baseChangeMap_snd, Category.assoc]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  let eFib : Pe ≅ Fib :=
    { hom := isoHom
      inv := isoInv
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp [isoHom, isoInv, fromCe, toP]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          dsimp only [isoInv]
          rw [pullback.lift_snd]
          apply (simplicialUndercategoryHomEquiv (pt de) Pe).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_naturality]
          dsimp only [fromDe]
          rw [Equiv.apply_symm_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            have h1 := simplicialUndercategoryHomEquiv_naturality (pt d) isoHom
              (pullback.fst φ _ ≫ pullback.snd p πd)
            rw [← h1]
            dsimp only [isoHom]
            rw [pullback.lift_fst_assoc]
            dsimp only [toP]
            rw [pullback.lift_snd, simplicialUndercategoryHomEquiv_change, ← prod_id,
              CategoryTheory.Functor.map_id, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd]
            exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp [isoHom, isoInv, fromCe, toP]
          · simp only [Category.assoc, isoHom, pullback.lift_fst, toP, pullback.lift_snd,
              isoInv, pullback.lift_snd_assoc]
            apply (simplicialUndercategoryHomEquiv (pt d) Fib).injective
            apply Subtype.ext
            rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
              Category.id_comp]
            simp [fromDe]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hMapVertex : eFib.hom.app (op ⦋0⦌) (relativeInitialTargetVertex pe ce) =
      strictFiberVertex φ x rfl := by
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero]
    have hsf : pt (strictFiberVertex φ x rfl) = pullback.lift (pt x) (𝟙 Δ[0])
        (by rw [Category.id_comp, SSet.const_comp]) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    have h1 : pt (eFib.hom.app (op ⦋0⦌) (relativeInitialTargetVertex pe ce)) =
        pt (relativeInitialTargetVertex pe ce) ≫ eFib.hom :=
      (SSet.const_comp (X := Δ[0]) _ _).symm
    change pt (eFib.hom.app (op ⦋0⦌) (relativeInitialTargetVertex pe ce)) =
      pt (strictFiberVertex φ x rfl)
    rw [h1, hsf]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      dsimp only [pt]
      rw [const_relativeInitialTargetVertex, const_relativeInitialTargetVertex]
      apply pullback.hom_ext
      · dsimp only [toP]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
        change pt ce ≫ pullback.fst q (pt e) = pt c
        rw [hce_const, pullback.lift_fst]
      · dsimp only [toP]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
        apply (simplicialUndercategoryHomEquiv (pt d) Δ[0]).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp, simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv,
          simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv,
          simplicialUndercategoryIdVertex, simplicialUndercategoryIdVertex,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only
        rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from _) de, Category.assoc, hde_fst,
          SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hInit_fib : LeanFormalizations.Quasicategories.IsInitial Fib (strictFiberVertex φ x rfl) :=
    hMapVertex ▸ isInitial_of_iso eFib hInit_e
  -- Step 3: Since `φ(x) = id_e` is initial in `E_{e/}`, apply HTT Lemma 2.4.4.7.
  have hInit_base : LeanFormalizations.Quasicategories.IsInitial
      (simplicialUndercategory (pt e)) (φ.app (op ⦋0⦌) x) :=
    hφx.symm ▸ isInitial_simplicialUndercategoryIdVertex e
  have hInit_P : LeanFormalizations.Quasicategories.IsInitial P x :=
    hφ_cart.isInitial_of_isInitial_strictFiber x hInit_base hInit_fib
  -- Step 4: Conclude by Lemma 4.3.1.13 on `p`.
  exact (isRelativeInitial_iff_isInitial_pullback_undercategory p c).2 hInit_P

/-! ### Section 4: HTT Corollary 4.3.1.15 -/

/-- **HTT Corollary 4.3.1.15**. Given a commutative triangle of ∞-categories `p ≫ r = q` where
`q` and `r` are Cartesian fibrations, `p` is an inner fibration, and `p` carries `q`-Cartesian
morphisms to `r`-Cartesian morphisms, and any functor `s : E' ⟶ E` of ∞-categories: a diagram
`f' : K ⋆ Δ[0] ⟶ C ×_E E'` is a `p'`-colimit diagram if and only if `f' ≫ fst` is a
`p`-colimit diagram in `C`. -/
theorem isRelativeColimit_pullback_iff {K C D E E' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory] [E'.Quasicategory]
    {p : C ⟶ D} {q : C ⟶ E} {r : D ⟶ E} (w : p ≫ r = q)
    [InnerFibration p] (hq : IsCartesianFibration q) (hr : IsCartesianFibration r)
    (hpres : ∀ u : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge q u → IsCartesianEdge r (u ≫ p))
    (s : E' ⟶ E) (f' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q s) :
    IsRelativeColimit (baseChangeMap w s) f' ↔
      IsRelativeColimit p (f' ≫ pullback.fst q s) := by
  refine ⟨fun hf' ↦ ?_, isRelativeColimit_pullback_of_isRelativeColimit w s f'⟩
  let p' := baseChangeMap w s
  let f := f' ≫ pullback.fst q s
  let f₀' := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f'
  let f₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  have hf₀ : f₀' ≫ pullback.fst q s = f₀ := by simp [f₀', f₀, f]
  have hf₀_p : f₀' ≫ p' ≫ pullback.fst r s = f₀ ≫ p := by
    rw [baseChangeMap_fst, ← Category.assoc, hf₀]
  have hf₀_q : f₀' ≫ pullback.snd q s ≫ s = f₀ ≫ q := by
    rw [← Category.assoc, Category.assoc f₀', ← pullback.condition, ← Category.assoc, hf₀]
  rw [isRelativeColimit_iff_isRelativeInitial_undercategory] at hf' ⊢
  let c' : (simplicialUndercategory f₀') _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv f₀').symm ⟨f', rfl⟩
  let c : (simplicialUndercategory f₀) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv f₀).symm ⟨f, rfl⟩
  let pU := simplicialUndercategoryPostcomp f₀ p
  let qU := simplicialUndercategoryPostcomp f₀ q
  let rU := simplicialUndercategoryChange (r := f₀ ≫ q) (f₀ ≫ p) (𝟙 K) r (by simp [w])
  have wU : pU ≫ rU = qU := by
    apply (simplicialUndercategoryHomEquiv (f₀ ≫ q) _).injective; apply Subtype.ext
    simp only [pU, qU, rU, simplicialUndercategoryPostcomp, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_change_id, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc, w]
  have : (simplicialUndercategory f₀).Quasicategory := quasicategory_simplicialUndercategory f₀
  have : (simplicialUndercategory (f₀ ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (f₀ ≫ p)
  have : (simplicialUndercategory (f₀ ≫ q)).Quasicategory :=
    quasicategory_simplicialUndercategory (f₀ ≫ q)
  have : InnerFibration pU := innerFibration_simplicialUndercategoryPostcomp f₀ p
  have hqU : IsCartesianFibration qU := isCartesianFibration_simplicialUndercategoryPostcomp f₀ hq
  have hrU : IsCartesianFibration rU := by
    have hr' := isCartesianFibration_simplicialUndercategoryPostcomp (f₀ ≫ p) hr
    have heq : (f₀ ≫ p) ≫ r = f₀ ≫ q := by rw [Category.assoc, w]
    have hIsoSq : ∀ {g : K ⟶ E} (hg : (f₀ ≫ p) ≫ r = g) (hw : 𝟙 K ≫ (f₀ ≫ p) ≫ r = g),
        simplicialUndercategoryChange (f₀ ≫ p) (𝟙 K) r hw ≫
          (eqToIso (congrArg simplicialUndercategory hg)).inv =
          𝟙 _ ≫ simplicialUndercategoryPostcomp (f₀ ≫ p) r := by
      rintro _ rfl hw
      simp [simplicialUndercategoryPostcomp]
    exact isCartesianFibration_of_isPullback (IsPullback.of_horiz_isIso ⟨(hIsoSq heq _).symm⟩) hr'
  have : InnerFibration rU := hrU.innerFibration
  have hpresU : ∀ u : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory f₀,
      IsCartesianEdge qU u → IsCartesianEdge rU (u ≫ pU) := by
    intro u hu
    have huC : IsCartesianEdge q (u ≫ simplicialUndercategoryProjection f₀) :=
      (isCartesianEdge_simplicialUndercategoryPostcomp_iff f₀ hq u).1 hu
    have huD : IsCartesianEdge r ((u ≫ pU) ≫ simplicialUndercategoryProjection (f₀ ≫ p)) := by
      rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc]
      exact hpres _ huC
    have h1 := isCartesianEdge_simplicialUndercategoryPostcomp_of_isCartesianEdge (f₀ ≫ p) hr
      (u ≫ pU) huD
    have heq : (f₀ ≫ p) ≫ r = f₀ ≫ q := by rw [Category.assoc, w]
    have hCastEdge : ∀ {g : K ⟶ E} (hg : (f₀ ≫ p) ≫ r = g) (hw : 𝟙 K ≫ (f₀ ≫ p) ≫ r = g),
        IsCartesianEdge (simplicialUndercategoryPostcomp (f₀ ≫ p) r) (u ≫ pU) →
          IsCartesianEdge (simplicialUndercategoryChange (f₀ ≫ p) (𝟙 K) r hw) (u ≫ pU) := by
      rintro _ rfl hw h
      exact h
    exact hCastEdge heq _ h1
  let qU' := simplicialUndercategoryPostcomp f₀' (pullback.snd q s)
  let rU' := simplicialUndercategoryChange (r := f₀' ≫ pullback.snd q s) (f₀' ≫ p') (𝟙 K)
    (pullback.snd r s) (by rw [Category.id_comp, Category.assoc, baseChangeMap_snd])
  have wU' : simplicialUndercategoryPostcomp f₀' p' ≫ rU' = qU' := by
    apply (simplicialUndercategoryHomEquiv _ _).injective; apply Subtype.ext
    simp only [qU', rU', simplicialUndercategoryPostcomp, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_change_id, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc, p', baseChangeMap_snd]
  let e' := qU'.app (op ⦋0⦌) c'
  let e := qU.app (op ⦋0⦌) c
  have hc'_fib : IsRelativeInitial (baseChangeMap wU' (pt e'))
      (strictFiberVertex qU' c' rfl) := by
    refine isRelativeInitial_pullback_of_isRelativeInitial wU' (pt e')
      (strictFiberVertex qU' c' rfl) ?_
    have hfst : (pullback.fst qU' (pt e')).app (op ⦋0⦌) (strictFiberVertex qU' c' rfl) = c' := by
      have hsf : pt (strictFiberVertex qU' c' rfl) = pullback.lift (pt c') (𝟙 Δ[0])
          (by rw [Category.id_comp, SSet.const_comp]) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      have h1 : pt (strictFiberVertex qU' c' rfl) ≫ pullback.fst qU' (pt e') = pt c' := by
        rw [hsf, pullback.lift_fst]
      have h2 := congrArg SSet.yonedaEquiv h1
      simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using h2
    rwa [hfst]
  let sU : simplicialUndercategory (f₀' ≫ pullback.snd q s) ⟶ simplicialUndercategory (f₀ ≫ q) :=
    simplicialUndercategoryChange (r := f₀ ≫ q) (f₀' ≫ pullback.snd q s) (𝟙 K) s
      (by rw [Category.id_comp, Category.assoc, hf₀_q])
  have hsUe' : sU.app (op ⦋0⦌) e' = e := by
    apply (simplicialUndercategoryVertexEquiv (f₀ ≫ q)).injective; apply Subtype.ext
    rw [← simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
    have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (f₀ ≫ q) Δ[0] z).val)
      (SSet.const_comp (X := Δ[0]) e' sU)
    rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp] at h1
    rw [← h1, simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
    simp only [e', e, qU', qU, c', c, simplicialUndercategoryVertexEquiv_postcomp,
      Equiv.apply_symm_apply, Category.assoc, pullback.condition, f]
  let fstC : simplicialUndercategory f₀' ⟶ simplicialUndercategory f₀ :=
    simplicialUndercategoryChange (r := f₀) f₀' (𝟙 K) (pullback.fst q s)
      (by rw [Category.id_comp, hf₀])
  let fstD : simplicialUndercategory (f₀' ≫ p') ⟶ simplicialUndercategory (f₀ ≫ p) :=
    simplicialUndercategoryChange (r := f₀ ≫ p) (f₀' ≫ p') (𝟙 K) (pullback.fst r s)
      (by rw [Category.id_comp, Category.assoc, hf₀_p])
  have hpbC : IsPullback fstC qU' qU sU := by
    let iso := simplicialUndercategoryPullbackIso (IsPullback.of_hasPullback q s) f₀'
    have h1 : IsPullback (iso.hom ≫ pullback.fst _ _) (iso.hom ≫ pullback.snd _ _) _ _ :=
      (IsPullback.of_hasPullback _ _).of_iso iso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc])
        (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc])
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
    have hIsoC1 : ∀ {g : K ⟶ C} (hg : f₀' ≫ pullback.fst q s = g)
        (hw : 𝟙 K ≫ f₀' ≫ pullback.fst q s = g),
        simplicialUndercategoryChange (r := f₀' ≫ pullback.fst q s) f₀' (𝟙 K)
          (pullback.fst q s) (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hg)).hom =
        simplicialUndercategoryChange (r := g) f₀' (𝟙 K) (pullback.fst q s) hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hIsoC2 : ∀ {g : K ⟶ C} (hg : f₀' ≫ pullback.fst q s = g),
        simplicialUndercategoryChange (r := f₀' ≫ pullback.fst q s ≫ q) (f₀' ≫ pullback.fst q s)
          (𝟙 K) q (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory (by rw [← Category.assoc, hg]))).hom =
        (eqToIso (congrArg simplicialUndercategory hg)).hom ≫ simplicialUndercategoryPostcomp g q := by
      rintro _ rfl
      apply (simplicialUndercategoryHomEquiv _ _).injective; apply Subtype.ext
      simp [simplicialUndercategoryPostcomp,
        simplicialUndercategoryHomEquiv_change_id, ← prod_id, CategoryTheory.Functor.map_id]
    have hIsoC3 : ∀ {g : K ⟶ E} (hg : f₀' ≫ pullback.fst q s ≫ q = g)
        (hw : 𝟙 K ≫ (f₀' ≫ pullback.snd q s) ≫ s = g),
        simplicialUndercategoryChange (r := f₀' ≫ pullback.fst q s ≫ q) (f₀' ≫ pullback.snd q s)
          (𝟙 K) s (by simp [pullback.condition]) ≫
          (eqToIso (congrArg simplicialUndercategory hg)).hom =
        simplicialUndercategoryChange (r := g) (f₀' ≫ pullback.snd q s) (𝟙 K) s hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hfq : f₀' ≫ pullback.fst q s ≫ q = f₀ ≫ q := by rw [← Category.assoc, hf₀]
    refine h1.of_iso (Iso.refl _) (eqToIso (congrArg simplicialUndercategory hf₀)) (Iso.refl _)
      (eqToIso (congrArg simplicialUndercategory hfq))
      (by rw [Iso.refl_hom, Category.id_comp, simplicialUndercategoryPullbackIso_hom_fst]; exact hIsoC1 hf₀ _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id,
            simplicialUndercategoryPullbackIso_hom_snd])
      (hIsoC2 hf₀)
      (by rw [Iso.refl_hom, Category.id_comp]; exact hIsoC3 hfq _)
  have hpbD : IsPullback fstD rU' rU sU := by
    let iso := simplicialUndercategoryPullbackIso (IsPullback.of_hasPullback r s) (f₀' ≫ p')
    have h1 : IsPullback (iso.hom ≫ pullback.fst _ _) (iso.hom ≫ pullback.snd _ _) _ _ :=
      (IsPullback.of_hasPullback _ _).of_iso iso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc])
        (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc])
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
    have hcomp_eq : (f₀' ≫ p') ≫ pullback.fst r s ≫ r = f₀ ≫ q := by
      rw [← Category.assoc, Category.assoc f₀', hf₀_p, Category.assoc, w]
    have hsnd_eq : (f₀' ≫ p') ≫ pullback.snd r s = f₀' ≫ pullback.snd q s := by
      rw [Category.assoc, baseChangeMap_snd]
    have hfst_eq : (f₀' ≫ p') ≫ pullback.fst r s = f₀ ≫ p := by
      rw [Category.assoc, hf₀_p]
    have hIsoD1 : ∀ {g : K ⟶ D} (hg : (f₀' ≫ p') ≫ pullback.fst r s = g)
        (hw : 𝟙 K ≫ (f₀' ≫ p') ≫ pullback.fst r s = g),
        simplicialUndercategoryChange (r := (f₀' ≫ p') ≫ pullback.fst r s) (f₀' ≫ p') (𝟙 K)
          (pullback.fst r s) (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hg)).hom =
        simplicialUndercategoryChange (r := g) (f₀' ≫ p') (𝟙 K) (pullback.fst r s) hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hIsoD2 : ∀ {g : K ⟶ E'} (hg : (f₀' ≫ p') ≫ pullback.snd r s = g)
        (hw : 𝟙 K ≫ (f₀' ≫ p') ≫ pullback.snd r s = g),
        simplicialUndercategoryChange (r := (f₀' ≫ p') ≫ pullback.snd r s) (f₀' ≫ p') (𝟙 K)
          (pullback.snd r s) (by simp) ≫ (eqToIso (congrArg simplicialUndercategory hg)).hom =
        simplicialUndercategoryChange (r := g) (f₀' ≫ p') (𝟙 K) (pullback.snd r s) hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hIsoD3 : ∀ {gD : K ⟶ D} {gE : K ⟶ E}
        (hgD : (f₀' ≫ p') ≫ pullback.fst r s = gD)
        (hgE : (f₀' ≫ p') ≫ pullback.fst r s ≫ r = gE)
        (hw : 𝟙 K ≫ gD ≫ r = gE),
        simplicialUndercategoryChange (r := (f₀' ≫ p') ≫ pullback.fst r s ≫ r)
          ((f₀' ≫ p') ≫ pullback.fst r s) (𝟙 K) r (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hgE)).hom =
        (eqToIso (congrArg simplicialUndercategory hgD)).hom ≫
          simplicialUndercategoryChange (r := gE) gD (𝟙 K) r hw := by
      rintro _ _ rfl rfl hw; simp
    have hIsoD4 : ∀ {gE' : K ⟶ E'} {gE : K ⟶ E}
        (hgE' : (f₀' ≫ p') ≫ pullback.snd r s = gE')
        (hgE : (f₀' ≫ p') ≫ pullback.fst r s ≫ r = gE)
        (hw : 𝟙 K ≫ gE' ≫ s = gE),
        simplicialUndercategoryChange (r := (f₀' ≫ p') ≫ pullback.fst r s ≫ r)
          ((f₀' ≫ p') ≫ pullback.snd r s) (𝟙 K) s (by simp [pullback.condition]) ≫
          (eqToIso (congrArg simplicialUndercategory hgE)).hom =
        (eqToIso (congrArg simplicialUndercategory hgE')).hom ≫
          simplicialUndercategoryChange (r := gE) gE' (𝟙 K) s hw := by
      rintro _ _ rfl rfl hw; simp
    refine h1.of_iso (Iso.refl _) (eqToIso (congrArg simplicialUndercategory hfst_eq))
      (eqToIso (congrArg simplicialUndercategory hsnd_eq))
      (eqToIso (congrArg simplicialUndercategory hcomp_eq))
      (by rw [Iso.refl_hom, Category.id_comp, simplicialUndercategoryPullbackIso_hom_fst]; exact hIsoD1 hfst_eq _)
      (by rw [Iso.refl_hom, Category.id_comp, simplicialUndercategoryPullbackIso_hom_snd]; exact hIsoD2 hsnd_eq _)
      (hIsoD3 hfst_eq hcomp_eq _)
      (hIsoD4 hsnd_eq hcomp_eq _)
  have hpbFibC : IsPullback (pullback.fst qU' (pt e') ≫ fstC)
      (pullback.snd qU' (pt e')) qU (pt e) := by
    have hcomp := (IsPullback.of_hasPullback qU' (pt e')).paste_horiz hpbC
    have hsU_const : pt e' ≫ sU = pt e := by dsimp only [pt]; rw [SSet.const_comp, hsUe']
    rwa [hsU_const] at hcomp
  have hpbFibD : IsPullback (pullback.fst rU' (pt e') ≫ fstD)
      (pullback.snd rU' (pt e')) rU (pt e) := by
    have hcomp := (IsPullback.of_hasPullback rU' (pt e')).paste_horiz hpbD
    have hsU_const : pt e' ≫ sU = pt e := by dsimp only [pt]; rw [SSet.const_comp, hsUe']
    rwa [hsU_const] at hcomp
  let eFibC : pullback qU' (pt e') ≅ pullback qU (pt e) := hpbFibC.isoPullback
  let eFibD : pullback rU' (pt e') ≅ pullback rU (pt e) := hpbFibD.isoPullback
  have heFib_comm : baseChangeMap wU' (pt e') ≫ eFibD.hom =
      eFibC.hom ≫ baseChangeMap wU (pt e) := by
    apply pullback.hom_ext
    · have hcomm : simplicialUndercategoryPostcomp f₀' p' ≫ fstD = fstC ≫ pU :=
        (undercategoryChange_comp _ _ _ _ _ _ _).trans
          ((undercategoryChange_congr rfl (baseChangeMap_fst w s)).trans
            (undercategoryChange_comp _ _ _ _ _ _ _).symm)
      calc (baseChangeMap wU' (pt e') ≫ eFibD.hom) ≫ pullback.fst rU (pt e)
          = baseChangeMap wU' (pt e') ≫ (eFibD.hom ≫ pullback.fst rU (pt e)) := Category.assoc _ _ _
        _ = baseChangeMap wU' (pt e') ≫ (pullback.fst rU' (pt e') ≫ fstD) := by
            rw [IsPullback.isoPullback_hom_fst]
        _ = (baseChangeMap wU' (pt e') ≫ pullback.fst rU' (pt e')) ≫ fstD :=
            (Category.assoc _ _ _).symm
        _ = (pullback.fst qU' (pt e') ≫ simplicialUndercategoryPostcomp f₀' p') ≫ fstD := by
            rw [baseChangeMap_fst]
        _ = pullback.fst qU' (pt e') ≫ (simplicialUndercategoryPostcomp f₀' p' ≫ fstD) :=
            Category.assoc _ _ _
        _ = pullback.fst qU' (pt e') ≫ (fstC ≫ pU) := by rw [hcomm]
        _ = (pullback.fst qU' (pt e') ≫ fstC) ≫ pU := (Category.assoc _ _ _).symm
        _ = (eFibC.hom ≫ pullback.fst qU (pt e)) ≫ pU := by
            rw [IsPullback.isoPullback_hom_fst]
        _ = eFibC.hom ≫ (pullback.fst qU (pt e) ≫ pU) := Category.assoc _ _ _
        _ = eFibC.hom ≫ (baseChangeMap wU (pt e) ≫ pullback.fst rU (pt e)) := by
            rw [baseChangeMap_fst]
        _ = (eFibC.hom ≫ baseChangeMap wU (pt e)) ≫ pullback.fst rU (pt e) :=
            (Category.assoc _ _ _).symm
    · simp only [Category.assoc, eFibD, eFibC, IsPullback.isoPullback_hom_snd,
        baseChangeMap_snd]
  have heFib_vertex : eFibC.hom.app (op ⦋0⦌) (strictFiberVertex qU' c' rfl) =
      strictFiberVertex qU c rfl := by
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero]
    have hsf1 : pt (strictFiberVertex qU' c' rfl) = pullback.lift (pt c') (𝟙 Δ[0])
        (by rw [Category.id_comp, SSet.const_comp]) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    have hsf2 : pt (strictFiberVertex qU c rfl) = pullback.lift (pt c) (𝟙 Δ[0])
        (by rw [Category.id_comp, SSet.const_comp]) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    have h1 : pt (eFibC.hom.app (op ⦋0⦌) (strictFiberVertex qU' c' rfl)) =
        pt (strictFiberVertex qU' c' rfl) ≫ eFibC.hom :=
      (SSet.const_comp (X := Δ[0]) _ _).symm
    change pt (eFibC.hom.app (op ⦋0⦌) (strictFiberVertex qU' c' rfl)) =
      pt (strictFiberVertex qU c rfl)
    rw [h1, hsf1, hsf2]
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc,
        pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv f₀ Δ[0]).injective; apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv,
        simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
      simp [c', c, f]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc_fib : IsRelativeInitial (baseChangeMap wU (pt e)) (strictFiberVertex qU c rfl) := by
    rw [← heFib_vertex]
    exact (isRelativeInitial_of_iso eFibC eFibD heFib_comm _).1 hc'_fib
  exact isRelativeInitial_of_fiber_isRelativeInitial wU hqU hpresU c hc_fib

/-! ### Section 5: HTT Corollary 4.3.1.16 -/

/-- Any simplicial undercategory in a terminal simplicial set is terminal. -/
private def isTerminal_simplicialUndercategory_of_isTerminal {K T : SSet.{u}}
    (hT : IsTerminal T) (p : K ⟶ T) : IsTerminal (simplicialUndercategory p) := by
  refine IsTerminal.ofUniqueHom
    (fun Y ↦ (simplicialUndercategoryHomEquiv p Y).symm ⟨hT.from _, hT.hom_ext _ _⟩)
    fun Y z ↦ ?_
  apply (simplicialUndercategoryHomEquiv p Y).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact hT.hom_ext _ _

/-- Relative colimits over a terminal simplicial set coincide with ordinary colimit diagrams. -/
theorem isColimitDiagram_iff_isRelativeColimit_of_isTerminal {K C T : SSet.{u}}
    (hT : IsTerminal T) (t : C ⟶ T) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔ IsRelativeColimit t f := by
  let f₀ := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let c := (simplicialUndercategoryVertexEquiv f₀).symm ⟨f, rfl⟩
  rw [IsColimitDiagram, IsInfinityColimit,
    isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]
  have h1 : trivialKanFibrations (simplicialUndercategoryProjection (pt c)) ↔
      trivialKanFibrations
        (simplicialUndercategoryChange (r := f₀) f (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp [f₀])) := by
    let arrIso : Arrow.mk (simplicialUndercategoryChange (r := f₀) f
        (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp [f₀])) ≅
      Arrow.mk (simplicialUndercategoryProjection (pt c)) :=
      Arrow.isoMk (simplicialUndercategoryConeVertexIso f) (Iso.refl _) (by
        dsimp only [Arrow.mk_hom, Iso.refl_hom]
        exact (simplicialUndercategoryConeVertexIso_hom_projection f).trans (Category.comp_id _).symm)
    exact (trivialKanFibrations.arrow_mk_iso_iff arrIso).symm
  rw [h1, IsRelativeColimit]
  let r := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f ≫ t) (f ≫ t)
    (simplicialJoinInl K Δ[0]) (𝟙 T) (by simp)
  let : IsIso r := isIso_of_isTerminal
    (isTerminal_simplicialUndercategory_of_isTerminal hT (f ≫ t))
    (isTerminal_simplicialUndercategory_of_isTerminal hT (simplicialJoinInl K Δ[0] ≫ f ≫ t)) r
  let eFst : relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) f t ≅
      simplicialUndercategory f₀ :=
    asIso (pullback.fst
      (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ f ≫ t) f₀ (𝟙 K) t _)
      r)
  let arrIso : Arrow.mk (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) f t) ≅
      Arrow.mk (simplicialUndercategoryChange (r := f₀) f (simplicialJoinInl K Δ[0]) (𝟙 C)
        (by simp [f₀])) :=
    Arrow.isoMk (Iso.refl _) eFst (by
      dsimp only [Arrow.mk_hom, Iso.refl_hom, eFst, asIso_hom]
      exact (Category.id_comp _).trans (simplicialUndercategoryRelativeComparison_fst _ _ _).symm)
  exact (trivialKanFibrations.arrow_mk_iso_iff arrIso).symm

/-- Every edge of `E` is `(𝟙 E)`-Cartesian. -/
private theorem isCartesianEdge_id {E : SSet.{u}} (u : (Δ[1] : SSet.{u}) ⟶ E) :
    IsCartesianEdge (𝟙 E) u := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n t b sq _
  exact CommSq.HasLift.mk' ⟨b, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id _⟩

/-- The identity morphism of any simplicial set is a Cartesian fibration. -/
private theorem isCartesianFibration_id (E : SSet.{u}) : IsCartesianFibration (𝟙 E) := by
  refine ⟨(SSet.innerFibration_iff (𝟙 E)).2 (MorphismProperty.of_isIso _ _),
    fun e y hy ↦ ⟨e, ?_, Category.comp_id _, isCartesianEdge_id e⟩⟩
  simpa only [Category.comp_id] using hy.symm

/-- **HTT Corollary 4.3.1.16**. Let `p : C ⟶ E` be a Cartesian fibration of ∞-categories,
`e` a vertex of `E`, and `f : K ⋆ Δ[0] ⟶ C_e` a diagram in the fiber over `e`. Then `f` is a
colimit diagram in `C_e` if and only if its image in `C` is a `p`-colimit diagram. -/
theorem isColimitDiagram_fiber_iff_isRelativeColimit {K C E : SSet.{u}}
    [C.Quasicategory] [E.Quasicategory]
    (p : C ⟶ E) (hp : IsCartesianFibration p) (e : E _⦋0⦌)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)) :
    IsColimitDiagram f ↔ IsRelativeColimit p (f ≫ pullback.fst p (SSet.const e)) := by
  let : InnerFibration p := hp.innerFibration
  let : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  have h1 := isRelativeColimit_pullback_iff (Category.comp_id p) hp (isCartesianFibration_id E)
    (fun _ _ ↦ isCartesianEdge_id _) (pt e) f
  have hT : IsTerminal (pullback (𝟙 E) (pt e)) :=
    IsTerminal.ofIso stdSimplex.isTerminalObj₀
      (asIso (pullback.snd (𝟙 E) (pt e))).symm
  exact (isColimitDiagram_iff_isRelativeColimit_of_isTerminal hT _ f).trans h1

end

end HigherToposTheory
