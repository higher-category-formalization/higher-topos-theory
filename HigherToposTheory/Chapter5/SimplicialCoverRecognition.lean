module

public import HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.NerveHornFillers
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness

/-!
# Recognizing the simplicial cover classified by a map to a group nerve

The comparison uses the original explicit cover and its projection.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.simplicialCover

noncomputable section

variable {G : Type u} [Group G]
variable {A B : SSet.{u}}

/-- Pulling back an explicit cover along a map gives the cover classified by the composite. -/
theorem projection_isPullback (f : A ⟶ B) {α : A ⟶ BG G} {β : B ⟶ BG G}
    (h : f ≫ β = α) :
    IsPullback (projection α) (mapOver f h) f (projection β) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (mapOver_projection f h).symm n, ?_, ?_⟩
  · intro p q hpq
    simp only [projection_app, mapOver_app] at hpq
    exact Prod.ext hpq.1 (congrArg (Prod.snd : B.obj n × G → G) hpq.2)
  · rintro a ⟨b, x⟩ hab
    change f.app n a = b at hab
    let p : (simplicialCover α).obj n := (a, x)
    exact ⟨p, projection_app α n p, (mapOver_app f h n p).trans (Prod.ext hab rfl)⟩

/-- Every simplicial operator gives a pullback square with the actual covering projection. -/
theorem projection_app_isPullback (α : A ⟶ BG G) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    IsPullback ((projection α).app n) ((simplicialCover α).map θ) (A.map θ)
      ((projection α).app m) := by
  rw [Types.isPullback_iff]
  refine ⟨(projection α).naturality θ |>.symm, ?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨a', y⟩ ⟨ha, hxy⟩
    change a = a' at ha
    subst a'
    exact Prod.ext rfl (mul_right_cancel (congrArg Prod.snd hxy))
  · rintro a ⟨b, y⟩ hab
    change A.map θ a = b at hab
    let g := simplexOriginEdge α a (θ.unop.toOrderHom 0)
    refine ⟨(a, y * g), projection_app α n _, Prod.ext hab ?_⟩
    change y * g * g⁻¹ = y
    rw [mul_assoc, mul_inv_cancel, mul_one]

/-- The cover of `α` is obtained by pulling back the actual standard cover over the group nerve. -/
theorem isPullback_standardProjection (α : A ⟶ BG G) :
    IsPullback (projection α) (mapOver α (Category.comp_id α)) α (projection (𝟙 (BG G))) :=
  projection_isPullback α (Category.comp_id α)

/-- The standard cover projection is an inner fibration once its total space is known to be a
quasicategory. The comparison to the codiscrete nerve supplies that instance. -/
theorem standardProjection_innerFibration [(simplicialCover (𝟙 (BG G))).Quasicategory] :
    InnerFibration (projection (𝟙 (BG G))) := by
  constructor
  rintro _ _ _ ⟨i, h₀, hₙ⟩
  constructor
  intro f g sq
  obtain ⟨l, hl⟩ := Quasicategory.hornFilling h₀ hₙ f
  obtain ⟨_, _, unique⟩ := strictSegal_existsUnique_innerHornFiller (Nerve.strictSegal (SingleObj G))
    h₀ hₙ (f ≫ projection (𝟙 (BG G)))
  refine ⟨⟨⟨l, hl.symm, ?_⟩⟩⟩
  have hp := congrArg (fun k ↦ k ≫ projection (𝟙 (BG G))) hl.symm
  exact (unique _ (by simpa only [Category.assoc] using hp)).trans (unique g sq.w.symm).symm

/-- The explicit cover of a quasicategory over the group nerve is again a quasicategory. -/
theorem quasicategory_of_standard [(simplicialCover (𝟙 (BG G))).Quasicategory]
    [A.Quasicategory] (α : A ⟶ BG G) : (simplicialCover α).Quasicategory := by
  let : InnerFibration (projection α) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (isPullback_standardProjection α).flip
      (standardProjection_innerFibration (G := G)).mem)
  exact quasicategory_of_innerFibration (projection α)

/-- Lifting an edge from its prescribed source is unique, with the actual target label
obtained by transport along that edge. -/
def liftEdge (α : A ⟶ BG G) {x y : A _⦋0⦌} (e : A.Edge x y) (g : G) :
    (simplicialCover α).Edge (x, g) (y, g * (simplexOriginEdge α e.edge 1)⁻¹) := by
  refine Edge.mk (e.edge, g) ?_ ?_
  · refine Prod.ext e.src_eq ?_
    change g * (simplexOriginEdge α e.edge 0)⁻¹ = g
    have hzero : simplexOriginEdge α e.edge 0 = 1 := by
      exact ((α.app (op ⦋1⦌) e.edge) : ComposableArrows (SingleObj G) 1).map'_self 0
    rw [hzero, inv_one, mul_one]
  · exact Prod.ext e.tgt_eq rfl

@[simp]
theorem liftEdge_map_projection (α : A ⟶ BG G) {x y : A _⦋0⦌}
    (e : A.Edge x y) (g : G) : (liftEdge α e g).map (projection α) = e := by
  apply Edge.ext
  exact projection_app α _ _

private theorem edge_eq_of_source_of_projection (α : A ⟶ BG G)
    {s t : (simplicialCover α) _⦋1⦌}
    (h : (projection α).app _ s = (projection α).app _ t)
    (hs : (simplicialCover α).δ 1 s = (simplicialCover α).δ 1 t) : s = t :=
  Types.ext_of_isPullback (projection_app_isPullback α (SimplexCategory.δ 1).op) h hs

/-- A triangle whose three edges already lift compatibly lifts with exactly those edges. -/
theorem liftCompStruct (α : A ⟶ BG G) {x y z : (simplicialCover α) _⦋0⦌}
    {e : (simplicialCover α).Edge x y} {f : (simplicialCover α).Edge y z}
    {g : (simplicialCover α).Edge x z}
    (t : Edge.CompStruct (e.map (projection α)) (f.map (projection α)) (g.map (projection α))) :
    Nonempty (Edge.CompStruct e f g) := by
  let X := simplicialCover α
  obtain ⟨s, hp, h₂⟩ := Types.exists_of_isPullback
    (projection_app_isPullback α (SimplexCategory.δ (n := 1) 2).op) t.simplex e.edge t.d₂
  have hδ (i : Fin 3) : (projection α).app _ (X.δ i s) = A.δ i t.simplex := by
    rw [δ_naturality_apply, hp]
  have h₁ : X.δ 1 s = g.edge := by
    apply edge_eq_of_source_of_projection α ((hδ 1).trans t.d₁)
    have hfaces : X.δ (n := 1) 1 ≫ X.δ 1 = X.δ (n := 1) 2 ≫ X.δ 1 :=
      X.δ_comp_δ_self (i := 1)
    exact (ConcreteCategory.congr_hom hfaces s).trans
      ((congrArg (X.δ 1) h₂).trans (e.src_eq.trans g.src_eq.symm))
  have h₀ : X.δ 0 s = f.edge := by
    apply edge_eq_of_source_of_projection α ((hδ 0).trans t.d₀)
    have hfaces : X.δ (n := 1) 0 ≫ X.δ 1 = X.δ (n := 1) 2 ≫ X.δ 0 :=
      (X.δ_comp_δ (i := 0) (j := 1) (by decide)).symm
    exact (ConcreteCategory.congr_hom hfaces s).trans
      ((congrArg (X.δ 0) h₂).trans (e.tgt_eq.trans f.src_eq.symm))
  exact ⟨Edge.CompStruct.mk s h₂ h₀ h₁⟩

/-- A map on arrows induced by the explicit cover projection is injective. -/
theorem faithful_mapHomotopyCategory_projection (α : A ⟶ BG G) [A.Quasicategory]
    [(simplicialCover α).Quasicategory] : (mapHomotopyCategory (projection α)).Faithful := by
  constructor
  intro x y
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      intro f g h
      obtain ⟨e₀, he₀⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
      obtain ⟨e₁, he₁⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
      let e : (simplicialCover α).Edge x y := e₀
      let e' : (simplicialCover α).Edge x y := e₁
      have he : HomotopyCategory.homMk e = f := he₀
      have he' : HomotopyCategory.homMk e' = g := he₁
      rw [← he, ← he'] at h ⊢
      change HomotopyCategory.homMk (e.map (projection α)) =
        HomotopyCategory.homMk (e'.map (projection α)) at h
      obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
        (e := e.map (projection α)) (f := (Edge.id _).map (projection α))
        (g := e'.map (projection α)) (by simpa using h)
      obtain ⟨s⟩ := liftCompStruct α t
      simpa using HomotopyCategory.homMk_comp_homMk s

private theorem mapHomotopyCategory_pullback_comm {P B C D : SSet.{u}}
    {a : P ⟶ B} {b : P ⟶ C} {f : B ⟶ D} {p : C ⟶ D} (sq : IsPullback a b f p) :
    mapHomotopyCategory a ⋙ mapHomotopyCategory f = mapHomotopyCategory b ⋙ mapHomotopyCategory p := by
  have h : hoFunctor.map a ≫ hoFunctor.map f = hoFunctor.map b ≫ hoFunctor.map p := by
    rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, sq.w]
  exact congrArg Cat.Hom.toFunctor h

/-- A fully faithful classifying functor with a connected, thin standard cover gives exactly
one morphism between any two vertices of the actual lifted homotopy category. -/
@[instance_reducible] noncomputable def uniqueHomotopyCategoryHom_of_fullyFaithful (α : A ⟶ BG G) [A.Quasicategory]
    [(simplicialCover (𝟙 (BG G))).Quasicategory]
    (hstd : ∀ x y : (simplicialCover (𝟙 (BG G))).HomotopyCategory, Unique (x ⟶ y))
    (hα : (mapHomotopyCategory α).FullyFaithful) (x y : (simplicialCover α).HomotopyCategory) :
    Unique (x ⟶ y) := by
  let σ := projection (𝟙 (BG G))
  let b := mapOver α (Category.comp_id α)
  let a := projection α
  let sq : IsPullback a b α σ := isPullback_standardProjection α
  let : InnerFibration σ := standardProjection_innerFibration
  let : (simplicialCover α).Quasicategory := quasicategory_of_standard α
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      let ax : A.HomotopyCategory := .mk (a.app _ x)
      let ay : A.HomotopyCategory := .mk (a.app _ y)
      let bx : (simplicialCover (𝟙 (BG G))).HomotopyCategory := .mk (b.app _ x)
      let by' : (simplicialCover (𝟙 (BG G))).HomotopyCategory := .mk (b.app _ y)
      let ε := (hstd bx by').default
      let hx : (mapHomotopyCategory α).obj ax = (mapHomotopyCategory σ).obj bx :=
        congrArg HomotopyCategory.mk (LeanFormalizations.Quasicategories.pullback_vertex_eq sq x)
      let hy : (mapHomotopyCategory α).obj ay = (mapHomotopyCategory σ).obj by' :=
        congrArg HomotopyCategory.mk (LeanFormalizations.Quasicategories.pullback_vertex_eq sq y)
      let g : ax ⟶ ay := hα.preimage (eqToHom hx ≫ (mapHomotopyCategory σ).map ε ≫ eqToHom hy.symm)
      have hg : (mapHomotopyCategory α).map g ≫ eqToHom hy =
          eqToHom hx ≫ (mapHomotopyCategory σ).map ε := by
        simp [g]
      let t := (LeanFormalizations.Quasicategories.exists_hom_of_isPullback_of_innerFibration
        sq g ε hg).choose
      refine { default := t, uniq := fun s ↦ ?_ }
      apply (faithful_mapHomotopyCategory_projection α).map_injective
      apply hα.map_injective
      let hcomm := mapHomotopyCategory_pullback_comm sq
      let u := hstd ((mapHomotopyCategory b).obj (HomotopyCategory.mk x))
        ((mapHomotopyCategory b).obj (HomotopyCategory.mk y))
      have ht : (mapHomotopyCategory b).map s = (mapHomotopyCategory b).map t :=
        (u.uniq _).trans (u.uniq _).symm
      exact (Functor.congr_hom hcomm s).trans (by
        simp only [Functor.comp_map, ht]
        exact (Functor.congr_hom hcomm t).symm)

private noncomputable def fullyFaithful_of_bijective_based_end {C D : Type u} [Category C]
    [IsGroupoid C] [Category D] (F : C ⥤ D) (b : C)
    (hconn : ∀ x : C, Nonempty (b ⟶ x))
    (hπ₁ : Function.Bijective (F.map (X := b) (Y := b))) : F.FullyFaithful := by
  have h (x y : C) : Function.Bijective (F.map (X := x) (Y := y)) := by
    constructor
    · intro s t heq
      let a := asIso (hconn x).some
      let c := asIso (hconn y).some
      have hst : a.hom ≫ s ≫ c.inv = a.hom ≫ t ≫ c.inv :=
        hπ₁.1 (by simp only [Functor.map_comp, heq])
      exact (cancel_mono c.inv).1 ((cancel_epi a.hom).1 hst)
    · intro s
      let a := asIso (hconn x).some
      let c := asIso (hconn y).some
      obtain ⟨t, ht⟩ := hπ₁.2 (F.map a.hom ≫ s ≫ F.map c.inv)
      refine ⟨a.inv ≫ t ≫ c.hom, ?_⟩
      rw [F.map_comp, F.map_comp, ht]
      change (F.mapIso a).inv ≫ ((F.mapIso a).hom ≫ s ≫ (F.mapIso c).inv) ≫ (F.mapIso c).hom = s
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  let : F.Full := ⟨fun {x y} ↦ (h x y).surjective⟩
  let : F.Faithful := ⟨fun {x y} ↦ (h x y).injective⟩
  exact Functor.FullyFaithful.ofFullyFaithful F

private theorem nonempty_hom_of_connected [A.KanComplex] [A.IsConnected]
    (x y : A _⦋0⦌) : Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  let : IsGroupoid A.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have h := (π₀.mk_eq_mk_iff x y).1 (Subsingleton.elim _ _)
  induction h with
  | rel _ _ h => exact ⟨HomotopyCategory.homMk h.some⟩
  | refl _ => exact ⟨𝟙 _⟩
  | symm _ _ _ ih => exact ⟨inv ih.some⟩
  | trans _ _ _ _ _ h₁ h₂ => exact ⟨h₁.some ≫ h₂.some⟩

/-- On a connected Kan complex, a classifying map inducing an isomorphism on the based
fundamental group induces a fully faithful functor on the homotopy category. -/
noncomputable def fullyFaithful_classifying_of_bijective_based_end (α : A ⟶ BG G)
    [A.KanComplex] [A.IsConnected] (b : A _⦋0⦌)
    (hπ₁ : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk b))) :
    (mapHomotopyCategory α).FullyFaithful := by
  let : IsGroupoid A.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  exact fullyFaithful_of_bijective_based_end _ (HomotopyCategory.mk b)
    (fun x ↦ nonempty_hom_of_connected b (HomotopyCategory.objEquiv x)) hπ₁

end
end HigherToposTheory.simplicialCover
