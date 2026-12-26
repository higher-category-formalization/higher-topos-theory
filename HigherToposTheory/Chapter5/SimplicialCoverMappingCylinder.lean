module

public import HigherToposTheory.Chapter5.RealizedMappingCylinder
public import HigherToposTheory.Chapter5.SimplicialMappingTelescope

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology

/-!
# Simplicial covers of mapping cylinders

The explicit cover over a group nerve commutes with the simplicial mapping cylinder.
The comparison carries the lifted time-zero source to the time-zero source of the
cylinder of the lifted map. This supplies the actual pair for the covering-space
version of the finite attachment argument in HTT Remark 5.4.1.6.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.simplicialCover

noncomputable section

variable {G : Type u} [Group G]

/-- The lift of a map commuting with the specified maps to the group nerve. -/
def mapOver {A B : SSet.{u}} (f : A ⟶ B) {α : A ⟶ BG G} {β : B ⟶ BG G}
    (h : f ≫ β = α) : simplicialCover α ⟶ simplicialCover β :=
  (overFunctor G).map (Over.homMk f h : Over.mk α ⟶ Over.mk β)

@[simp]
lemma mapOver_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {α : A ⟶ BG G} {β : B ⟶ BG G} {γ : C ⟶ BG G}
    (hf : f ≫ β = α) (hg : g ≫ γ = β) :
    mapOver f hf ≫ mapOver g hg = mapOver (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  ext n ⟨s, x⟩
  rfl

lemma mulLeft_mapOver {A B : SSet.{u}} (f : A ⟶ B)
    {α : A ⟶ BG G} {β : B ⟶ BG G} (h : f ≫ β = α) (g : G) :
    mulLeft α g ≫ mapOver f h = mapOver f h ≫ mulLeft β g := by
  ext n ⟨s, x⟩
  rfl

/-- The projection of the explicit cover to the original simplicial set. -/
@[expose] def projection {A : SSet.{u}} (α : A ⟶ BG G) : simplicialCover α ⟶ A where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

@[simp]
theorem projection_app {A : SSet.{u}} (α : A ⟶ BG G) (n : SimplexCategoryᵒᵖ)
    (p : (simplicialCover α).obj n) : (projection α).app n p = p.1 := rfl

@[simp]
theorem mapOver_app {A B : SSet.{u}} (f : A ⟶ B)
    {α : A ⟶ BG G} {β : B ⟶ BG G} (h : f ≫ β = α) (n : SimplexCategoryᵒᵖ)
    (p : (simplicialCover α).obj n) : (mapOver f h).app n p = (f.app n p.1, p.2) := by
  cases p
  rfl

@[reassoc]
theorem mapOver_projection {A B : SSet.{u}} (f : A ⟶ B)
    {α : A ⟶ BG G} {β : B ⟶ BG G} (h : f ≫ β = α) :
    mapOver f h ≫ projection β = projection α ≫ f := by
  ext n ⟨s, x⟩
  rfl

@[reassoc (attr := simp)]
theorem mulLeft_projection {A : SSet.{u}} (α : A ⟶ BG G) (g : G) :
    mulLeft α g ≫ projection α = projection α := by
  ext n ⟨s, x⟩
  rfl

/-- Pulling the classifying map back along the first projection places the second factor
outside the cover, with its simplicial operators unchanged. -/
def productIso {A : SSet.{u}} (T : SSet.{u}) (α : A ⟶ BG G) :
    simplicialCover (fst A T ≫ α) ≅ simplicialCover α ⊗ T where
  hom :=
    { app n := TypeCat.ofHom fun p ↦ ((p.1.1, p.2), p.1.2)
      naturality := by
        intro n m θ
        rfl }
  inv :=
    { app n := TypeCat.ofHom fun p ↦ ((p.1.1, p.2), p.1.2)
      naturality := by
        intro n m θ
        rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {A B : SSet.{u}} (f : A ⟶ B) (α : B ⟶ BG G)

private theorem cylinderInl_over :
    cylInl f ≫ (cylProj f ≫ α) = fst A Δ[1] ≫ (f ≫ α) := by
  rw [cylInl_comp_proj_assoc]

private theorem cylinderInr_over :
    cylInr f ≫ (cylProj f ≫ α) = α := by
  simp

private theorem cylinderLeft_over :
    cylLeft f ≫ (cylProj f ≫ α) = f ≫ α := by
  simp

private theorem cylinder_isPushout : IsPushout
    (mapOver (SSet.ι₁ (X := A)) (SSet.ι₁_fst_assoc A (f ≫ α)))
    (map f α)
    (mapOver (cylInl f) (cylinderInl_over f α))
    (mapOver (cylInr f) (cylinderInr_over f α)) := by
  let u : Over.mk (f ≫ α) ⟶ Over.mk (fst A Δ[1] ≫ (f ≫ α)) :=
    Over.homMk SSet.ι₁ (SSet.ι₁_fst_assoc A (f ≫ α))
  let v : Over.mk (f ≫ α) ⟶ Over.mk α := Over.homMk f rfl
  let i : Over.mk (fst A Δ[1] ≫ (f ≫ α)) ⟶ Over.mk (cylProj f ≫ α) :=
    Over.homMk (cylInl f) (cylinderInl_over f α)
  let j : Over.mk α ⟶ Over.mk (cylProj f ≫ α) :=
    Over.homMk (cylInr f) (cylinderInr_over f α)
  have h : IsPushout u v i j := by
    apply IsPushout.of_map (Over.forget (BG G))
    · apply (Over.forget (BG G)).map_injective
      rw [Functor.map_comp, Functor.map_comp]
      change SSet.ι₁ ≫ cylInl f = f ≫ cylInr f
      exact (mappingCylinder_isPushout f).w
    · exact mappingCylinder_isPushout f
  have hv : (overFunctor G).map v = map f α := by
    ext n ⟨s, x⟩
    rfl
  change IsPushout ((overFunctor G).map u) (map f α)
    ((overFunctor G).map i) ((overFunctor G).map j)
  rw [← hv]
  exact h.map (overFunctor G)

private theorem cylinder_isPushout' : IsPushout
    (SSet.ι₁ (X := simplicialCover (f ≫ α))) (map f α)
    ((productIso (Δ[1] : SSet.{u}) (f ≫ α)).inv ≫
      mapOver (cylInl f) (cylinderInl_over f α))
    (mapOver (cylInr f) (cylinderInr_over f α)) := by
  refine (cylinder_isPushout f α).of_iso (Iso.refl _) (productIso Δ[1] (f ≫ α))
    (Iso.refl _) (Iso.refl _) ?_ (by simp) (by simp) (by simp)
  rw [Iso.refl_hom, Category.id_comp]
  ext n ⟨s, x⟩ <;> rfl

/-- The cover of the original cylinder is the cylinder of the lift of the original map. -/
def mappingCylinderIso :
    simplicialCover (cylProj f ≫ α) ≅ mappingCylinder (map f α) :=
  (cylinder_isPushout' f α).isoIsPushout _ _ (mappingCylinder_isPushout (map f α))

private lemma mapOver_inl_mappingCylinderIso_hom :
    mapOver (cylInl f) (cylinderInl_over f α) ≫ (mappingCylinderIso f α).hom =
      (productIso Δ[1] (f ≫ α)).hom ≫ cylInl (map f α) := by
  have h := IsPushout.inl_isoIsPushout_hom _ _ (cylinder_isPushout' f α)
    (mappingCylinder_isPushout (map f α))
  simpa only [mappingCylinderIso, Category.assoc, Iso.hom_inv_id_assoc] using
    congrArg ((productIso Δ[1] (f ≫ α)).hom ≫ ·) h

/-- The comparison carries the original lifted time-zero inclusion to time zero of the
cylinder of the lifted map. -/
theorem mapOver_left_mappingCylinderIso_hom :
    mapOver (cylLeft f) (α := f ≫ α) (β := cylProj f ≫ α) (by simp) ≫
      (mappingCylinderIso f α).hom =
      cylLeft (map f α) := by
  have hι₀ : mapOver (SSet.ι₀ (X := A)) (SSet.ι₀_fst_assoc A (f ≫ α)) ≫
      (productIso Δ[1] (f ≫ α)).hom = SSet.ι₀ := by
    ext n ⟨s, x⟩ <;> rfl
  have hleft : mapOver (cylLeft f) (cylinderLeft_over f α) =
      mapOver (SSet.ι₀ (X := A)) (SSet.ι₀_fst_assoc A (f ≫ α)) ≫
        mapOver (cylInl f) (cylinderInl_over f α) := by
    rw [mapOver_comp]
    ext n ⟨s, x⟩
    exact Prod.ext (congrArg (fun k : A ⟶ mappingCylinder f ↦ k.app n s)
      (ι₀_comp_cylInl f).symm) rfl
  rw [hleft, Category.assoc, mapOver_inl_mappingCylinderIso_hom, ← Category.assoc, hι₀,
    ι₀_comp_cylInl]

/-- The comparison carries the original lifted target inclusion to the target summand of the
cylinder of the lifted map. -/
theorem mapOver_inr_mappingCylinderIso_hom :
    mapOver (cylInr f) (α := α) (β := cylProj f ≫ α) (by simp) ≫
      (mappingCylinderIso f α).hom =
      cylInr (map f α) :=
  IsPushout.inr_isoIsPushout_hom _ _ (cylinder_isPushout' f α)
    (mappingCylinder_isPushout (map f α))

private lemma prismDeck_ι₁ (g : G) :
    SSet.ι₁ ≫ (mulLeft (f ≫ α) g ▷ (Δ[1] : SSet.{u})) =
      mulLeft (f ≫ α) g ≫ SSet.ι₁ := by
  ext n ⟨s, x⟩ <;> rfl

/-- The deck map on the cylinder of the lifted map, induced by left multiplication
on the source and target covers. -/
def mappingCylinderDeck (g : G) : mappingCylinder (map f α) ⟶ mappingCylinder (map f α) :=
  (mappingCylinder_isPushout (map f α)).desc
    ((mulLeft (f ≫ α) g ▷ (Δ[1] : SSet.{u})) ≫ cylInl (map f α))
    (mulLeft α g ≫ cylInr (map f α)) (by
      rw [← Category.assoc, prismDeck_ι₁, Category.assoc, (mappingCylinder_isPushout (map f α)).w,
        ← Category.assoc, mulLeft_map, Category.assoc])

@[reassoc (attr := simp)]
theorem cylInl_mappingCylinderDeck (g : G) :
    cylInl (map f α) ≫ mappingCylinderDeck f α g =
      (mulLeft (f ≫ α) g ▷ (Δ[1] : SSet.{u})) ≫ cylInl (map f α) :=
  (mappingCylinder_isPushout (map f α)).inl_desc ..

@[reassoc (attr := simp)]
theorem cylInr_mappingCylinderDeck (g : G) :
    cylInr (map f α) ≫ mappingCylinderDeck f α g = mulLeft α g ≫ cylInr (map f α) :=
  (mappingCylinder_isPushout (map f α)).inr_desc ..

/-- The deck map preserves the actual time-zero source and restricts there to left
multiplication in the original source cover. -/
@[reassoc (attr := simp)]
theorem cylLeft_mappingCylinderDeck (g : G) :
    cylLeft (map f α) ≫ mappingCylinderDeck f α g =
      mulLeft (f ≫ α) g ≫ cylLeft (map f α) := by
  have hι₀ : SSet.ι₀ ≫ (mulLeft (f ≫ α) g ▷ (Δ[1] : SSet.{u})) =
      mulLeft (f ≫ α) g ≫ SSet.ι₀ := by
    ext n ⟨s, x⟩ <;> rfl
  rw [← ι₀_comp_cylInl, Category.assoc, cylInl_mappingCylinderDeck,
    ← Category.assoc, hι₀, Category.assoc]

private lemma productIso_prismDeck (g : G) :
    mulLeft (fst A Δ[1] ≫ (f ≫ α)) g ≫ (productIso Δ[1] (f ≫ α)).hom =
      (productIso Δ[1] (f ≫ α)).hom ≫ (mulLeft (f ≫ α) g ▷ (Δ[1] : SSet.{u})) := by
  ext n ⟨⟨s, t⟩, x⟩ <;> rfl

/-- The cylinder comparison intertwines left multiplication with the deck maps
induced on the actual mapping cylinder of the lifted map. -/
theorem mappingCylinderIso_deck (g : G) :
    mulLeft (cylProj f ≫ α) g ≫ (mappingCylinderIso f α).hom =
      (mappingCylinderIso f α).hom ≫ mappingCylinderDeck f α g := by
  let e := (mappingCylinderIso f α).hom
  let d := mappingCylinderDeck f α g
  apply (cylinder_isPushout f α).hom_ext
  · let l := mapOver (cylInl f) (cylinderInl_over f α)
    let a := (productIso Δ[1] (f ≫ α)).hom
    let c := cylInl (map f α)
    let q := mulLeft (fst A Δ[1] ≫ (f ≫ α)) g
    let r := mulLeft (f ≫ α) g ▷ (Δ[1] : SSet.{u})
    have hleg : l ≫ e = a ≫ c := mapOver_inl_mappingCylinderIso_hom f α
    have hdeck : c ≫ d = r ≫ c := cylInl_mappingCylinderDeck f α g
    calc
      l ≫ mulLeft (cylProj f ≫ α) g ≫ e = q ≫ l ≫ e := by
        simpa only [Category.assoc] using
          congrArg (· ≫ e) (mulLeft_mapOver (cylInl f) (cylinderInl_over f α) g).symm
      _ = q ≫ a ≫ c := congrArg (q ≫ ·) hleg
      _ = a ≫ r ≫ c := by
        simpa only [Category.assoc] using congrArg (· ≫ c) (productIso_prismDeck f α g)
      _ = a ≫ c ≫ d := congrArg (a ≫ ·) hdeck.symm
      _ = l ≫ e ≫ d := by
        simpa only [Category.assoc] using congrArg (· ≫ d) hleg.symm
  · let j := mapOver (cylInr f) (cylinderInr_over f α)
    let c := cylInr (map f α)
    let q := mulLeft α g
    have hleg : j ≫ e = c := mapOver_inr_mappingCylinderIso_hom f α
    have hdeck : c ≫ d = q ≫ c := cylInr_mappingCylinderDeck f α g
    calc
      j ≫ mulLeft (cylProj f ≫ α) g ≫ e = q ≫ j ≫ e := by
        simpa only [Category.assoc] using
          congrArg (· ≫ e) (mulLeft_mapOver (cylInr f) (cylinderInr_over f α) g).symm
      _ = q ≫ c := congrArg (q ≫ ·) hleg
      _ = c ≫ d := hdeck.symm
      _ = j ≫ e ≫ d := by
        simpa only [Category.assoc] using congrArg (· ≫ d) hleg.symm

instance mono_mapOver {X Y : SSet.{u}} (p : X ⟶ Y) [Mono p]
    {β : X ⟶ BG G} {γ : Y ⟶ BG G} (h : p ≫ γ = β) : Mono (mapOver p h) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  apply (mono_iff_injective _).2
  rintro ⟨s, x⟩ ⟨t, y⟩ e
  change (p.app n s, x) = (p.app n t, y) at e
  have hp := (NatTrans.mono_iff_mono_app p).1 inferInstance n
  have hx : x = y := congrArg (fun w : Y.obj n × G ↦ w.2) e
  exact Prod.ext ((mono_iff_injective _).1 hp (congrArg Prod.fst e)) hx

/-- The cover of the original mapping-cylinder pair with the lifted time-zero source. -/
def liftedMappingCylinderPair : SSetPair.{u} :=
  SSetPair.of (mapOver (cylLeft f) (cylinderLeft_over f α))

/-- Identification of the lifted original pair with the actual cylinder pair of the lifted map. -/
def mappingCylinderPairIso :
    liftedMappingCylinderPair f α ≅ mappingCylinderPair (map f α) :=
  MorphismProperty.Arrow.isoMk (Iso.refl _) (mappingCylinderIso f α) (by
    change 𝟙 _ ≫ cylLeft (map f α) =
      mapOver (cylLeft f) (cylinderLeft_over f α) ≫ (mappingCylinderIso f α).hom
    rw [Category.id_comp, mapOver_left_mappingCylinderIso_hom])

/-- After realization and passage to singular simplices, the lifted original pair
has the actual source subspace of the realized cylinder of the lifted map. -/
def singularPairIsoLiftedCylinderRange :
    realizationSingularPair.obj (liftedMappingCylinderPair f α) ≅
      singularSubsetPair (RealizedMappingCylinder.sourceSubspace (map f α)) :=
  realizationSingularPair.mapIso (mappingCylinderPairIso f α) ≪≫
    RealizedMappingCylinder.singularPairIsoSubspace (map f α)

private lemma prismProjection_ι₀ :
    SSet.ι₀ ≫ (projection (f ≫ α) ▷ (Δ[1] : SSet.{u})) =
      projection (f ≫ α) ≫ SSet.ι₀ := by
  ext n ⟨s, x⟩ <;> rfl

private lemma prismProjection_ι₁ :
    SSet.ι₁ ≫ (projection (f ≫ α) ▷ (Δ[1] : SSet.{u})) =
      projection (f ≫ α) ≫ SSet.ι₁ := by
  ext n ⟨s, x⟩ <;> rfl

/-- Forget the lift on both parts of the cylinder of the lifted map. -/
def mappingCylinderProjection : mappingCylinder (map f α) ⟶ mappingCylinder f :=
  (mappingCylinder_isPushout (map f α)).desc
    ((projection (f ≫ α) ▷ (Δ[1] : SSet.{u})) ≫ cylInl f)
    (projection α ≫ cylInr f) (by
      rw [← Category.assoc, prismProjection_ι₁, Category.assoc, (mappingCylinder_isPushout f).w,
        ← Category.assoc]
      rfl)

@[reassoc (attr := simp)]
theorem cylInl_mappingCylinderProjection :
    cylInl (map f α) ≫ mappingCylinderProjection f α =
      (projection (f ≫ α) ▷ (Δ[1] : SSet.{u})) ≫ cylInl f :=
  (mappingCylinder_isPushout (map f α)).inl_desc ..

@[reassoc (attr := simp)]
theorem cylInr_mappingCylinderProjection :
    cylInr (map f α) ≫ mappingCylinderProjection f α = projection α ≫ cylInr f :=
  (mappingCylinder_isPushout (map f α)).inr_desc ..

/-- Forgetting the lift on the time-zero source agrees with its original cover projection. -/
@[reassoc (attr := simp)]
theorem cylLeft_mappingCylinderProjection :
    cylLeft (map f α) ≫ mappingCylinderProjection f α = projection (f ≫ α) ≫ cylLeft f := by
  rw [← ι₀_comp_cylInl, Category.assoc, cylInl_mappingCylinderProjection,
    ← Category.assoc, prismProjection_ι₀, Category.assoc, ι₀_comp_cylInl]

private lemma productIso_projection :
    (productIso Δ[1] (f ≫ α)).hom ≫ (projection (f ≫ α) ▷ (Δ[1] : SSet.{u})) =
      projection (fst A Δ[1] ≫ (f ≫ α)) := rfl

/-- The comparison with the lifted cylinder is over the original mapping cylinder. -/
theorem mappingCylinderIso_projection :
    (mappingCylinderIso f α).hom ≫ mappingCylinderProjection f α =
      projection (cylProj f ≫ α) := by
  apply (cylinder_isPushout f α).hom_ext
  · let i := mapOver (cylInl f) (cylinderInl_over f α)
    have h := mapOver_inl_mappingCylinderIso_hom f α
    calc
      i ≫ (mappingCylinderIso f α).hom ≫ mappingCylinderProjection f α =
          (productIso Δ[1] (f ≫ α)).hom ≫ cylInl (map f α) ≫
            mappingCylinderProjection f α := by
        simpa only [Category.assoc] using congrArg (· ≫ mappingCylinderProjection f α) h
      _ = projection (fst A Δ[1] ≫ (f ≫ α)) ≫ cylInl f := by
        rw [cylInl_mappingCylinderProjection]
        simpa only [Category.assoc] using congrArg (· ≫ cylInl f) (productIso_projection f α)
      _ = i ≫ projection (cylProj f ≫ α) := (mapOver_projection _ _).symm
  · let j := mapOver (cylInr f) (cylinderInr_over f α)
    have h := mapOver_inr_mappingCylinderIso_hom f α
    calc
      j ≫ (mappingCylinderIso f α).hom ≫ mappingCylinderProjection f α =
          cylInr (map f α) ≫ mappingCylinderProjection f α := by
        simpa only [Category.assoc] using congrArg (· ≫ mappingCylinderProjection f α) h
      _ = projection α ≫ cylInr f := cylInr_mappingCylinderProjection f α
      _ = j ≫ projection (cylProj f ≫ α) := (mapOver_projection _ _).symm

end

end HigherToposTheory.simplicialCover
