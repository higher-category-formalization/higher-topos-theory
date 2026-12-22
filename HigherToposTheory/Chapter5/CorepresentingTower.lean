module

public import HigherToposTheory.Chapter5.DiagramCorepresentingCones
import all HigherToposTheory.Chapter5.DiagramCorepresentingCones
import Mathlib.CategoryTheory.Functor.OfSequence

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {F : ℕᵒᵖ ⥤ SSet.{u}} (d : Cone F) {T : SSet.{u}}
  (x : (Δ[0] : SSet.{u}) ⟶ d.pt) (c : T ⟶ d.pt)

private theorem corepresentingLeftFibrationMap_id {C : SSet.{u}}
    (a : (Δ[0] : SSet.{u}) ⟶ C) (b : T ⟶ C) :
    corepresentingLeftFibrationMap (𝟙 C) (Category.comp_id a) (Category.comp_id b) =
      𝟙 (corepresentingLeftFibration a b) := by
  let M := corepresentingLeftFibrationMap (𝟙 C) (Category.comp_id a) (Category.comp_id b)
  have h : simplicialUndercategoryPostcompTo a (𝟙 C) (Category.comp_id a) = 𝟙 _ := by
    apply (simplicialUndercategoryHomEquiv a _).injective
    apply Subtype.ext
    rw [← Category.id_comp (simplicialUndercategoryPostcompTo a (𝟙 C) (Category.comp_id a)),
      simplicialUndercategoryHomEquiv_postcompTo, Category.comp_id]
  apply Over.OverMorphism.ext
  change M.left = 𝟙 _
  apply pullback.hom_ext
  · rw [corepresentingLeftFibrationMap_fst, h, Category.comp_id, Category.id_comp]
  · rw [Category.id_comp]
    exact Over.w M

/-- The actual corepresenting left fibrations of the point and the diagram
restricted along a cone form an inverse tower. Every map is postcomposition
along the original transition in the ambient tower. -/
def corepresentingTower : ℕᵒᵖ ⥤ Over T where
  obj n := corepresentingLeftFibration (x ≫ d.π.app n) (c ≫ d.π.app n)
  map {m n} f := corepresentingLeftFibrationMap (F.map f)
    ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) (d.w f)))
    ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) (d.w f)))
  map_id n := by
    have h := F.map_id n
    generalize_proofs
    generalize F.map (𝟙 n) = f at *
    subst f
    exact corepresentingLeftFibrationMap_id _ _
  map_comp f g :=
    (corepresentingLeftFibrationMap_comp (F.map_comp f g).symm _ _ _ _ _ _).symm

/-- The cone on the corepresenting tower with the original
corepresenting object at its vertex. -/
def corepresentingTowerCone : Cone (corepresentingTower d x c) where
  pt := corepresentingLeftFibration x c
  π :=
    { app n := corepresentingLeftFibrationMap (d.π.app n) rfl rfl
      naturality m n f := by
        let j := corepresentingLeftFibrationMap (d.π.app n)
          (x := x) (c := c) rfl rfl
        change 𝟙 _ ≫ j = _
        have hx : (x ≫ d.π.app m) ≫ F.map f = x ≫ d.π.app n :=
          (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (d.w f))
        have hc : (c ≫ d.π.app m) ≫ F.map f = c ≫ d.π.app n :=
          (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (d.w f))
        exact (Category.id_comp j).trans
          (corepresentingLeftFibrationMap_comp (d.w f) rfl hx rfl rfl hc rfl).symm }

private abbrev corepresentingProbeOver {C U : SSet.{u}}
    {a : (Δ[0] : SSet.{u}) ⟶ C} {b : T ⟶ C}
    (g : U ⟶ (corepresentingLeftFibration a b).left) : U ⟶ T :=
  g ≫ (corepresentingLeftFibration a b).hom

private abbrev corepresentingProbeJoin {C U : SSet.{u}}
    {a : (Δ[0] : SSet.{u}) ⟶ C} {b : T ⟶ C}
    (g : U ⟶ (corepresentingLeftFibration a b).left) : simplicialJoin Δ[0] U ⟶ C :=
  (simplicialUndercategoryHomEquiv a U (g ≫ pullback.fst _ _)).val

private theorem corepresentingProbeJoin_right {C U : SSet.{u}}
    {a : (Δ[0] : SSet.{u}) ⟶ C} {b : T ⟶ C}
    (g : U ⟶ (corepresentingLeftFibration a b).left) :
    simplicialJoinInr _ _ ≫ corepresentingProbeJoin g = corepresentingProbeOver g ≫ b := by
  rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition, ← Category.assoc]
  rfl

private theorem corepresentingProbeJoin_comp {C D U : SSet.{u}}
    {a : (Δ[0] : SSet.{u}) ⟶ C} {a' : (Δ[0] : SSet.{u}) ⟶ D}
    {b : T ⟶ C} {b' : T ⟶ D} (s : C ⟶ D) (ha : a ≫ s = a') (hb : b ≫ s = b')
    (g : U ⟶ (corepresentingLeftFibration a b).left) :
    corepresentingProbeJoin (g ≫ (corepresentingLeftFibrationMap s ha hb).left) =
      corepresentingProbeJoin g ≫ s := by
  dsimp only [corepresentingProbeJoin]
  rw [Category.assoc, corepresentingLeftFibrationMap_fst, ← Category.assoc,
    simplicialUndercategoryHomEquiv_postcompTo]

private theorem corepresentingProbe_hom_ext {C U : SSet.{u}}
    {a : (Δ[0] : SSet.{u}) ⟶ C} {b : T ⟶ C}
    {f g : U ⟶ (corepresentingLeftFibration a b).left}
    (h₁ : corepresentingProbeOver f = corepresentingProbeOver g)
    (h₂ : corepresentingProbeJoin f = corepresentingProbeJoin g) : f = g := by
  apply pullback.hom_ext
  · exact (simplicialUndercategoryHomEquiv a U).injective (Subtype.ext h₂)
  · exact h₁

private def corepresentingProbeMk {C U : SSet.{u}}
    {a : (Δ[0] : SSet.{u}) ⟶ C} {b : T ⟶ C}
    (m : U ⟶ T) (g : simplicialJoin Δ[0] U ⟶ C)
    (h₀ : simplicialJoinInl _ _ ≫ g = a)
    (h₁ : simplicialJoinInr _ _ ≫ g = m ≫ b) :
    U ⟶ (corepresentingLeftFibration a b).left :=
  pullback.lift ((simplicialUndercategoryHomEquiv a U).symm ⟨g, h₀⟩) m (by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact h₁)

private theorem corepresentingProbeJoin_mk {C U : SSet.{u}}
    {a : (Δ[0] : SSet.{u}) ⟶ C} {b : T ⟶ C}
    (m : U ⟶ T) (g : simplicialJoin Δ[0] U ⟶ C)
    (h₀ : simplicialJoinInl _ _ ≫ g = a)
    (h₁ : simplicialJoinInr _ _ ≫ g = m ≫ b) :
    corepresentingProbeJoin (corepresentingProbeMk m g h₀ h₁) = g := by
  dsimp only [corepresentingProbeJoin, corepresentingProbeMk]
  rw [pullback.lift_fst, Equiv.apply_symm_apply]

private abbrev zeroHom (n : ℕᵒᵖ) : n ⟶ op 0 :=
  (homOfLE (Nat.zero_le n.unop)).op

private theorem corepresentingTowerCone_left_π (n : ℕᵒᵖ) :
    ((Over.forget T).mapCone (corepresentingTowerCone d x c)).π.app n =
      (corepresentingLeftFibrationMap (d.π.app n) (x := x) (c := c) rfl rfl).left := rfl

/-- A limit of an inverse tower of ambient simplicial sets is preserved by
forming the pointed corepresenting objects over the common parameter. -/
def isLimit_corepresentingTowerCone_left (hd : IsLimit d) :
    IsLimit ((Over.forget T).mapCone (corepresentingTowerCone d x c)) := by
  let E := corepresentingTower d x c
  let B := E ⋙ Over.forget T
  let base (s : Cone B) := s.π.app (op 0) ≫ (E.obj (op 0)).hom
  have base_eq (s : Cone B) (n : ℕᵒᵖ) :
      s.π.app n ≫ (E.obj n).hom = base s := by
    let f := E.map (zeroHom n)
    have hf : s.π.app n ≫ f.left = s.π.app (op 0) := s.w (zeroHom n)
    calc
      _ = s.π.app n ≫ f.left ≫ (E.obj (op 0)).hom :=
        congrArg (s.π.app n ≫ ·) (Over.w f).symm
      _ = base s := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hf)
  let joinCone (s : Cone B) : Cone F :=
    { pt := simplicialJoin Δ[0] s.pt
      π :=
        { app n := corepresentingProbeJoin (s.π.app n)
          naturality m n f := by
            let M := E.map f
            have hp : s.π.app m ≫ M.left = s.π.app n := s.w f
            let z := corepresentingProbeJoin (s.π.app n)
            change 𝟙 _ ≫ z = _
            refine (Category.id_comp z).trans ?_
            refine (congrArg (fun q ↦ corepresentingProbeJoin q) hp.symm).trans ?_
            have hx : (x ≫ d.π.app m) ≫ F.map f = x ≫ d.π.app n :=
              (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (d.w f))
            have hc : (c ≫ d.π.app m) ≫ F.map f = c ≫ d.π.app n :=
              (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (d.w f))
            exact corepresentingProbeJoin_comp (F.map f) hx hc (s.π.app m) } }
  let glue (s : Cone B) := hd.lift (joinCone s)
  have hGlue (s : Cone B) (n : ℕᵒᵖ) :
      glue s ≫ d.π.app n = corepresentingProbeJoin (s.π.app n) :=
    hd.fac (joinCone s) n
  have hl (s : Cone B) : simplicialJoinInl _ _ ≫ glue s = x := by
    apply hd.hom_ext
    intro n
    rw [Category.assoc, hGlue]
    exact (simplicialUndercategoryHomEquiv (x ≫ d.π.app n) _ _).property
  have hr (s : Cone B) : simplicialJoinInr _ _ ≫ glue s = base s ≫ c := by
    apply hd.hom_ext
    intro n
    calc
      _ = simplicialJoinInr Δ[0] s.pt ≫ corepresentingProbeJoin (s.π.app n) :=
        (Category.assoc _ _ _).trans (congrArg (simplicialJoinInr Δ[0] s.pt ≫ ·) (hGlue s n))
      _ = corepresentingProbeOver (s.π.app n) ≫ (c ≫ d.π.app n) :=
        corepresentingProbeJoin_right (s.π.app n)
      _ = base s ≫ c ≫ d.π.app n := congrArg (· ≫ c ≫ d.π.app n) (base_eq s n)
      _ = _ := (Category.assoc _ _ _).symm
  let extend (s : Cone B) := corepresentingProbeMk (base s) (glue s) (hl s) (hr s)
  have hbase (s : Cone B) : corepresentingProbeOver (extend s) = base s :=
    pullback.lift_snd _ _ _
  have hjoin (s : Cone B) : corepresentingProbeJoin (extend s) = glue s :=
    corepresentingProbeJoin_mk _ _ _ _
  refine IsLimit.mk extend ?_ ?_
  · intro s n
    let e := corepresentingLeftFibrationMap (d.π.app n) (x := x) (c := c) rfl rfl
    change extend s ≫ e.left = s.π.app n
    refine corepresentingProbe_hom_ext ?_ ?_
    · exact (Category.assoc (extend s) e.left _).trans
        ((congrArg (extend s ≫ ·) (Over.w e)).trans ((hbase s).trans (base_eq s n).symm))
    · exact (corepresentingProbeJoin_comp (d.π.app n) rfl rfl (extend s)).trans
        ((congrArg (· ≫ d.π.app n) (hjoin s)).trans (hGlue s n))
  · intro s m hm
    have hm' (n : ℕᵒᵖ) :
        m ≫ (corepresentingLeftFibrationMap (d.π.app n) (x := x) (c := c) rfl rfl).left =
          s.π.app n := hm n
    refine corepresentingProbe_hom_ext ?_ ?_
    · let e := corepresentingLeftFibrationMap (d.π.app (op 0)) (x := x) (c := c) rfl rfl
      calc
        _ = m ≫ e.left ≫ (E.obj (op 0)).hom := congrArg (m ≫ ·) (Over.w e).symm
        _ = base s := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hm' (op 0)))
        _ = _ := (hbase s).symm
    · rw [hjoin]
      apply hd.hom_ext
      intro n
      exact (corepresentingProbeJoin_comp (d.π.app n) rfl rfl m).symm.trans
        ((congrArg (fun q ↦ corepresentingProbeJoin q) (hm' n)).trans (hGlue s n).symm)

end

end HigherToposTheory
