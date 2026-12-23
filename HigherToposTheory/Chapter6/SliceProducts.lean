module

public import HigherToposTheory.Chapter6.ConstantConeShapes
public import HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# Products and slices

Let `v` and `w` be objects of a quasicategory `C` with product `v × w`. In the slice over `v`, a
morphism from an object `f : a ⟶ v` to the projection `v × w ⟶ v` is the same as a morphism
`a ⟶ w` of `C`. We prove this on homotopy classes, for a product given by a limit cone on two
points.

* `sliceSourceHom`: the morphism `a ⟶ b` of `C` under a homotopy class of morphisms of the slice
  from `f : a ⟶ x` to `g : b ⟶ x`.
* `IsLimitDiagram.exists_sliceSourceHom_comp_eq`, `IsLimitDiagram.eq_of_sliceSourceHom_comp_eq`:
  existence and uniqueness of the morphism of the slice with a given component in `w`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-! ### Morphisms of slices -/

private theorem tensorHomOf_δ_id (k : Fin 2) :
    AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ k) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (Fin.castSucc k) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases k <;> fin_cases i <;> rfl

private theorem overcategoryVertex_ofEq {a a' d : C _⦋0⦌} (f : Edge a d) (ha : a = a') :
    overcategoryVertex (f.ofEq ha rfl) = overcategoryVertex f := by
  subst ha
  rfl

/-- A `2`-simplex with sides `h`, `g` and `f` gives a morphism from `f` to `g` in the slice over
their common target, and this morphism lies over `h`. -/
theorem exists_edge_overcategoryVertex_of_compStruct {a b d : C _⦋0⦌} {h : Edge a b} {g : Edge b d}
    {f : Edge a d} (c : Edge.CompStruct h g f) :
    ∃ e : Edge (overcategoryVertex f) (overcategoryVertex g),
      (e.map (simplicialOvercategoryProjection _)).edge = h.edge := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let j := simplicialJoinStdIso.{u} 1 0
  let q : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    j.hom ≫ SSet.yonedaEquiv.symm c.simplex
  have hInr : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ q = p := by
    dsimp only [q, j]
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    have hLast : (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) =
        AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
    rw [← hLast, op_comp, CategoryTheory.Functor.map_comp]
    change C.δ 0 (C.δ 0 c.simplex) = d
    rw [c.d₀, g.tgt_eq]
  let y := (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨q, hInr⟩
  let u : (simplicialOvercategory p) _⦋1⦌ := SSet.yonedaEquiv y
  have hFace (k : Fin 2) (m : Edge (C.δ 1 (C.δ (Fin.castSucc k) c.simplex)) d)
      (hm : C.δ (Fin.castSucc k) c.simplex = m.edge) :
      (simplicialOvercategory p).δ k u = overcategoryVertex m := by
    apply (simplicialOvercategoryVertexEquiv p).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val]
    have hδ : SSet.yonedaEquiv.symm ((simplicialOvercategory p).δ k u) = stdSimplex.δ k ≫ y := by
      apply SSet.yonedaEquiv.injective
      dsimp only [u]
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rw [hδ, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    dsimp only [q, j]
    rw [← Category.assoc]
    have hComm : simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso.{u} 1 0).hom =
        (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ (Fin.castSucc k) := by
      have hStd := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ k) (𝟙 ⦋0⦌)
      rw [tensorHomOf_δ_id k, CategoryTheory.Functor.map_id] at hStd
      exact hStd
    rw [hComm, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hm
  have hSrc : (simplicialOvercategory p).δ 1 u = overcategoryVertex f := by
    have hSrcEq : a = C.δ 1 (C.δ (Fin.castSucc (1 : Fin 2)) c.simplex) := by
      change a = C.δ 1 (C.δ (1 : Fin 3) c.simplex)
      rw [c.d₁, f.src_eq]
    exact (hFace 1 (f.ofEq hSrcEq rfl) c.d₁).trans (overcategoryVertex_ofEq f hSrcEq)
  have hTgt : (simplicialOvercategory p).δ 0 u = overcategoryVertex g := by
    have hTgtEq : b = C.δ 1 (C.δ (Fin.castSucc (0 : Fin 2)) c.simplex) := by
      change b = C.δ 1 (C.δ (0 : Fin 3) c.simplex)
      rw [c.d₀, g.src_eq]
    exact (hFace 0 (g.ofEq hTgtEq rfl) c.d₀).trans (overcategoryVertex_ofEq g hTgtEq)
  refine ⟨Edge.mk u hSrc hTgt, ?_⟩
  have hinl : simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ j.hom = stdSimplex.δ (2 : Fin 3) :=
    LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base 1
  change (simplicialOvercategoryProjection p).app (op ⦋1⦌) u = h.edge
  rw [← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  dsimp only [q]
  rw [← Category.assoc, hinl, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact c.d₂

section SliceSource

variable {x a b c : C _⦋0⦌} {f : Edge a x} {g : Edge b x} {h : Edge c x}

/-- The homotopy class of morphisms `a ⟶ b` of `C` under a homotopy class of morphisms from
`f : a ⟶ x` to `g : b ⟶ x` in the slice over `x`. -/
def sliceSourceHom (k : HomotopyCategory.mk (overcategoryVertex f) ⟶
    HomotopyCategory.mk (overcategoryVertex g)) : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b :=
  eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex f).symm) ≫
    (mapHomotopyCategory (simplicialOvercategoryProjection _)).map k ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex g))

private theorem eqToHom_homMk_eqToHom {a a' b b' : C _⦋0⦌} (ha : a' = a) (hb : b' = b)
    {e : Edge a' b'} {e' : Edge a b} (he : e.edge = e'.edge) :
    eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
      eqToHom (congrArg HomotopyCategory.mk hb) = homMk e' := by
  subst ha hb
  rw [Edge.ext he, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

theorem sliceSourceHom_homMk {e : Edge (overcategoryVertex f) (overcategoryVertex g)}
    {e' : Edge a b} (he : (e.map (simplicialOvercategoryProjection _)).edge = e'.edge) :
    sliceSourceHom (homMk e) = homMk e' :=
  eqToHom_homMk_eqToHom (simplicialOvercategoryProjection_overcategoryVertex f)
    (simplicialOvercategoryProjection_overcategoryVertex g) he

@[simp]
theorem sliceSourceHom_id (f : Edge a x) :
    sliceSourceHom (𝟙 (HomotopyCategory.mk (overcategoryVertex f))) = 𝟙 _ := by
  rw [← HomotopyCategory.homMk_id, ← HomotopyCategory.homMk_id]
  exact sliceSourceHom_homMk (by
    rw [Edge.map_id, simplicialOvercategoryProjection_overcategoryVertex])

@[simp]
theorem sliceSourceHom_comp
    (k : HomotopyCategory.mk (overcategoryVertex f) ⟶ HomotopyCategory.mk (overcategoryVertex g))
    (l : HomotopyCategory.mk (overcategoryVertex g) ⟶ HomotopyCategory.mk (overcategoryVertex h)) :
    sliceSourceHom (k ≫ l) = sliceSourceHom k ≫ sliceSourceHom l := by
  have key {A A' B B' D D' : HomotopyCategory C} (ha : A = A') (hb : B' = B) (hd : D' = D)
      (k : A' ⟶ B') (l : B' ⟶ D') : eqToHom ha ≫ (k ≫ l) ≫ eqToHom hd =
        (eqToHom ha ≫ k ≫ eqToHom hb) ≫ eqToHom hb.symm ≫ l ≫ eqToHom hd := by
    subst ha hb hd
    simp
  let F := mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
  have hF {a : C _⦋0⦌} (f : Edge a x) : F.obj (HomotopyCategory.mk (overcategoryVertex f)) =
      HomotopyCategory.mk a :=
    congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex f)
  exact (congrArg (fun m ↦ eqToHom (hF f).symm ≫ m ≫ eqToHom (hF h)) (F.map_comp k l)).trans
    (key (hF f).symm (hF g) (hF h) (F.map k) (F.map l))

/-- The morphism under a morphism of the slice commutes with the structure maps. -/
theorem sliceSourceHom_comp_homMk [C.Quasicategory]
    (k : HomotopyCategory.mk (overcategoryVertex f) ⟶ HomotopyCategory.mk (overcategoryVertex g)) :
    sliceSourceHom k ≫ homMk g = homMk f := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom k
  have key {a a' b b' : C _⦋0⦌} (ha : a' = a) (hb : b' = b) {e : Edge a' b'} {f : Edge a x}
      {g : Edge b x} {f' : Edge a' x} {g' : Edge b' x} (hf : f'.edge = f.edge)
      (hg : g'.edge = g.edge) (H : homMk e ≫ homMk g' = homMk f') :
      (eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hb)) ≫ homMk g = homMk f := by
    subst ha hb
    rwa [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, ← Edge.ext hf,
      ← Edge.ext hg]
  exact key (simplicialOvercategoryProjection_overcategoryVertex f)
    (simplicialOvercategoryProjection_overcategoryVertex g)
    (overVertexEdgeStruct_overcategoryVertex f)
    (overVertexEdgeStruct_overcategoryVertex g) (overEdge_comp_homMk x e)

/-- A morphism which commutes with the structure maps in the homotopy category comes from the
slice. -/
theorem exists_sliceSourceHom_eq [C.Quasicategory]
    (k : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (hk : k ≫ homMk g = homMk f) :
    ∃ l : HomotopyCategory.mk (overcategoryVertex f) ⟶ HomotopyCategory.mk (overcategoryVertex g),
      sliceSourceHom l = k := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom k
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq (e := e) hk
  obtain ⟨l, hl⟩ := exists_edge_overcategoryVertex_of_compStruct c
  exact ⟨homMk l, sliceSourceHom_homMk hl⟩

end SliceSource

/-! ### Products -/

section Products

variable [C.Quasicategory] {v w : C _⦋0⦌}

omit [C.Quasicategory] in
private theorem isPullback_restrict_pair (v w : C _⦋0⦌) :
    IsPullback
      (simplicialOvercategoryRestrict (p := coprod.desc (SSet.const v) (SSet.const w))
        (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) (coprod.inl_desc _ _))
      (simplicialOvercategoryRestrict (p := coprod.desc (SSet.const v) (SSet.const w))
        (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) (coprod.inr_desc _ _))
      (simplicialOvercategoryProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C))
      (simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let P : SSet.{u} := Δ[0]
  have hpush : IsPushout (initial.to P) (initial.to P) (coprod.inl : P ⟶ twoPoints) coprod.inr :=
    IsPushout.of_hasBinaryCoproduct' P P
  let pBot : (⊥_ SSet.{u}) ⟶ C := initial.to C
  have hpb := isPullback_simplicialOvercategoryRestrict_of_isPushout hpush
    (p := (coprod.desc (SSet.const v) (SSet.const w) : twoPoints ⟶ C))
    (pB := (SSet.const v : P ⟶ C)) (pD := (SSet.const w : P ⟶ C)) (pA := pBot)
    (coprod.inl_desc _ _) (coprod.inr_desc _ _)
    (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _)
  have : IsIso (simplicialOvercategoryProjection pBot) :=
    isIso_simplicialOvercategoryProjection_of_isInitial
      (initialIsInitial : IsInitial (⊥_ SSet.{u})) pBot
  exact hpb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (simplicialOvercategoryProjection pBot))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((simplicialOvercategoryRestrict_projection _ _).trans (Category.id_comp _).symm)
    ((simplicialOvercategoryRestrict_projection _ _).trans (Category.id_comp _).symm)

omit [C.Quasicategory] in
private theorem vertexEquiv_restrict {S S' : SSet.{u}} (g : S' ⟶ S) {p : S ⟶ C} {r : S' ⟶ C}
    (h : g ≫ p = r) (z : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv r
        ((simplicialOvercategoryRestrict g h).app (op ⦋0⦌) z)).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫
        (simplicialOvercategoryVertexEquiv p z).val := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]

variable {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ C}

omit [C.Quasicategory] in
private theorem restrict_vertex_eq {S : SSet.{u}} {p : S ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hq : simplicialJoinInr _ _ ≫ q = p)
    (i : (Δ[0] : SSet.{u}) ⟶ S) {a x : C _⦋0⦌} (hi : i ≫ p = SSet.const x) {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q) :
    (simplicialOvercategoryRestrict i hi).app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) = overcategoryVertex ev := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [vertexEquiv_restrict, Equiv.apply_symm_apply,
    simplicialOvercategoryVertexEquiv_overcategoryVertex, hev]
  exact (Iso.hom_inv_id_assoc (simplicialJoinStdIso.{u} 0 0) _).symm

omit [C.Quasicategory] in
private theorem isFinal_pair {S : SSet.{u}} {p : S ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = p) :
    IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) := by
  subst hq
  exact hlim

variable (hlim : IsLimitDiagram q)
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const v) (SSet.const w))
  {ev₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) v}
  {ev₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) w}
  (h₁ : SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm ev₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ q)

include hlim hq h₁ h₂

/-- **Morphisms to a product over the first factor, existence.** Let `q` be a limit cone for the
pair `(v, w)` with projections `ev₁` and `ev₂`. Every morphism `g : a ⟶ w` is the second component
of a morphism from `f : a ⟶ v` to `ev₁` in the slice over `v`. -/
theorem IsLimitDiagram.exists_sliceSourceHom_comp_eq {a : C _⦋0⦌} (f : Edge a v)
    (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk w) :
    ∃ k : HomotopyCategory.mk (overcategoryVertex f) ⟶ HomotopyCategory.mk (overcategoryVertex ev₁),
      sliceSourceHom k ≫ homMk ev₂ = g := by
  obtain ⟨g, rfl⟩ : ∃ e : Edge a w, homMk e = g := exists_edge_of_homotopyCategory_hom g
  let r₁ := simplicialOvercategoryRestrict (p := coprod.desc (SSet.const v) (SSet.const w))
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) (coprod.inl_desc _ _)
  let r₂ := simplicialOvercategoryRestrict (p := coprod.desc (SSet.const v) (SSet.const w))
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) (coprod.inr_desc _ _)
  let π₁ := simplicialOvercategoryProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)
  let π₂ := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u}) ⟶ C)
  have hpb : IsPullback r₁ r₂ π₁ π₂ := isPullback_restrict_pair v w
  let z := (simplicialOvercategoryVertexEquiv _).symm ⟨q, hq⟩
  have hz₁ : r₁.app (op ⦋0⦌) z = _ := restrict_vertex_eq hq coprod.inl (coprod.inl_desc _ _) h₁
  have hz₂ : r₂.app (op ⦋0⦌) z = _ := restrict_vertex_eq hq coprod.inr (coprod.inr_desc _ _) h₂
  -- The pair `(f, g)` as an object of the slice over the pair `(v, w)`.
  obtain ⟨c, hc₁, hc₂⟩ : ∃ c, r₁.app (op ⦋0⦌) c = overcategoryVertex f ∧
      r₂.app (op ⦋0⦌) c = overcategoryVertex g := by
    have hc : SSet.yonedaEquiv.symm (overcategoryVertex f) ≫ π₁ =
        SSet.yonedaEquiv.symm (overcategoryVertex g) ≫ π₂ :=
      (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg _
        ((simplicialOvercategoryProjection_overcategoryVertex f).trans
          (simplicialOvercategoryProjection_overcategoryVertex g).symm)).trans
            (SSet.yonedaEquiv_symm_comp _ _).symm)
    refine ⟨SSet.yonedaEquiv (hpb.lift _ _ hc), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, hpb.lift_fst, Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, hpb.lift_snd, Equiv.apply_symm_apply]
  obtain ⟨m⟩ : Nonempty (Edge c z) := by
    obtain ⟨m, hm₁, hm₀⟩ := (isFinal_pair hlim hq).exists_hom c
    exact ⟨Edge.mk m hm₁ hm₀⟩
  let m₁ : Edge (overcategoryVertex f) (overcategoryVertex ev₁) := (m.map r₁).ofEq hc₁ hz₁
  let m₂ : Edge (overcategoryVertex g) (overcategoryVertex ev₂) := (m.map r₂).ofEq hc₂ hz₂
  have hm : (m₁.map π₁).edge = (m₂.map π₂).edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋1⦌)) m.edge
  let n : Edge a (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) :=
    (m₂.map (simplicialOvercategoryProjection _)).ofEq
      (simplicialOvercategoryProjection_overcategoryVertex g)
      (simplicialOvercategoryProjection_overcategoryVertex ev₂)
  refine ⟨homMk m₁, ?_⟩
  rw [sliceSourceHom_homMk (e' := n) hm, ← sliceSourceHom_homMk (e := m₂) (e' := n) rfl]
  exact sliceSourceHom_comp_homMk _

omit hlim hq h₁ h₂ [C.Quasicategory] in
private theorem homMk_eq_of_comp {A B : SSet.{u}} (F : A ⟶ B) {c c' z : A _⦋0⦌} {e : Edge c z}
    {e' : Edge c' z} {p : Edge c c'} (H : homMk p ≫ homMk e' = homMk e) {s t : B _⦋0⦌}
    {k k' : Edge s t} (hk : (e.map F).edge = k.edge) (hk' : (e'.map F).edge = k'.edge)
    (hp : (p.map F).edge = (Edge.id s).edge) : homMk k = homMk k' := by
  have H' : homMk (p.map F) ≫ homMk (e'.map F) = homMk (e.map F) :=
    ((mapHomotopyCategory F).map_comp _ _).symm.trans (congrArg (mapHomotopyCategory F).map H)
  have key {o o' r s t : B _⦋0⦌} {e : Edge o r} {e' : Edge o' r} {p : Edge o o'}
      (H : homMk p ≫ homMk e' = homMk e) {k k' : Edge s t} (hk : e.edge = k.edge)
      (hk' : e'.edge = k'.edge) (hp : p.edge = (Edge.id s).edge) : homMk k = homMk k' := by
    obtain rfl : o = s := by rw [← e.src_eq, hk, k.src_eq]
    obtain rfl : o' = o := by rw [← e'.src_eq, hk', k'.src_eq]
    obtain rfl : r = t := by rw [← e.tgt_eq, hk, k.tgt_eq]
    rw [Edge.ext hp, HomotopyCategory.homMk_id, Category.id_comp, Edge.ext hk, Edge.ext hk'] at H
    exact H.symm
  exact key H' hk hk' hp

/-- **Morphisms to a product over the first factor, uniqueness.** Let `q` be a limit cone for the
pair `(v, w)` with projections `ev₁` and `ev₂`. A homotopy class of morphisms from `f : a ⟶ v` to
`ev₁` in the slice over `v` is determined by its second component `a ⟶ w`. -/
theorem IsLimitDiagram.eq_of_sliceSourceHom_comp_eq {a : C _⦋0⦌} {f : Edge a v}
    {k k' : HomotopyCategory.mk (overcategoryVertex f) ⟶
      HomotopyCategory.mk (overcategoryVertex ev₁)}
    (h : sliceSourceHom k ≫ homMk ev₂ = sliceSourceHom k' ≫ homMk ev₂) : k = k' := by
  let r₁ := simplicialOvercategoryRestrict (p := coprod.desc (SSet.const v) (SSet.const w))
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) (coprod.inl_desc _ _)
  let r₂ := simplicialOvercategoryRestrict (p := coprod.desc (SSet.const v) (SSet.const w))
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) (coprod.inr_desc _ _)
  let π₁ := simplicialOvercategoryProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)
  let π₂ := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u}) ⟶ C)
  have hpb : IsPullback r₁ r₂ π₁ π₂ := isPullback_restrict_pair v w
  let z := (simplicialOvercategoryVertexEquiv _).symm ⟨q, hq⟩
  have hz₁ : r₁.app (op ⦋0⦌) z = _ := restrict_vertex_eq hq coprod.inl (coprod.inl_desc _ _) h₁
  have hz₂ : r₂.app (op ⦋0⦌) z = _ := restrict_vertex_eq hq coprod.inr (coprod.inr_desc _ _) h₂
  have : Mono (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) :=
    mono_of_mono_fac (coprod.inl_desc (𝟙 _) (𝟙 _))
  have hr : IsRightFibration r₁ := isRightFibration_simplicialOvercategoryRestrict _ _
  -- Every morphism of the slice over `v` lifts to the slice over the pair.
  have lift (m : Edge (overcategoryVertex f) (overcategoryVertex ev₁)) :
      ∃ (g : Edge a w) (c : (simplicialOvercategory
          (coprod.desc (SSet.const v) (SSet.const w) : twoPoints ⟶ C)) _⦋0⦌) (l : Edge c z),
        (l.map r₁).edge = m.edge ∧ r₁.app (op ⦋0⦌) c = overcategoryVertex f ∧
          r₂.app (op ⦋0⦌) c = overcategoryVertex g ∧
            sliceSourceHom (homMk m) ≫ homMk ev₂ = homMk g := by
    obtain ⟨c, l, hl⟩ : ∃ (c : _) (l : Edge c z), (l.map r₁).edge = m.edge := by
      obtain ⟨l, hl₀, hl, -⟩ := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge
        r₁).1 hr).1.2 (SSet.yonedaEquiv.symm m.edge) (SSet.const z) (by
          rw [Edge.δ_zero_yonedaEquiv_symm, SSet.const_comp, hz₁, SSet.yonedaEquiv_symm_zero])
      refine ⟨_, Edge.mk (SSet.yonedaEquiv l) rfl (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, hl₀, SSet.yonedaEquiv_const]), ?_⟩
      change r₁.app (op ⦋1⦌) (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
    have hc₁ : r₁.app (op ⦋0⦌) c = overcategoryVertex f := by
      rw [← (l.map r₁).src_eq, ← m.src_eq]
      exact congrArg _ hl
    have hw (n) (u) : π₁.app (op n) (r₁.app (op n) u) = π₂.app (op n) (r₂.app (op n) u) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op n)) u
    have ha : π₂.app (op ⦋0⦌) (r₂.app (op ⦋0⦌) c) = a := by
      rw [← hw, hc₁, simplicialOvercategoryProjection_overcategoryVertex]
    let g : Edge a w := (overVertexEdgeStruct w (r₂.app (op ⦋0⦌) c)).ofEq ha rfl
    have hg : r₂.app (op ⦋0⦌) c = overcategoryVertex g := by
      rw [overcategoryVertex_ofEq]
      exact (overcategoryVertex_overVertexEdgeStruct w _).symm
    refine ⟨g, c, l, hl, hc₁, hg, ?_⟩
    let m₂ : Edge (overcategoryVertex g) (overcategoryVertex ev₂) := (l.map r₂).ofEq hg hz₂
    let n : Edge a (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) :=
      (m₂.map π₂).ofEq (simplicialOvercategoryProjection_overcategoryVertex g)
        (simplicialOvercategoryProjection_overcategoryVertex ev₂)
    have hn : (m.map π₁).edge = n.edge := by
      change π₁.app (op ⦋1⦌) m.edge = _
      rw [← hl]
      exact hw _ l.edge
    rw [sliceSourceHom_homMk hn, ← sliceSourceHom_homMk (e := m₂) (e' := n) rfl]
    exact sliceSourceHom_comp_homMk _
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨m, rfl⟩ : ∃ m : Edge (overcategoryVertex f) (overcategoryVertex ev₁), homMk m = k :=
    exists_edge_of_homotopyCategory_hom k
  obtain ⟨m', rfl⟩ : ∃ m : Edge (overcategoryVertex f) (overcategoryVertex ev₁), homMk m = k' :=
    exists_edge_of_homotopyCategory_hom k'
  obtain ⟨g, c, l, hl, hc₁, hc₂, hg⟩ := lift m
  obtain ⟨g', c', l', hl', hc₁', hc₂', hg'⟩ := lift m'
  -- A morphism between the two lifts over the identity of `f`.
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq (e := Edge.id a) (f := g') (g := g) (by
    rw [HomotopyCategory.homMk_id, Category.id_comp, ← hg, ← hg', h])
  obtain ⟨n, hn⟩ := exists_edge_overcategoryVertex_of_compStruct t
  have hs : SSet.yonedaEquiv.symm (Edge.id (overcategoryVertex f)).edge ≫ π₁ =
      SSet.yonedaEquiv.symm n.edge ≫ π₂ := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    congr 1
    refine Eq.trans ?_ hn.symm
    change ((Edge.id (overcategoryVertex f)).map π₁).edge = _
    rw [Edge.map_id, simplicialOvercategoryProjection_overcategoryVertex]
  let P := SSet.yonedaEquiv (hpb.lift _ _ hs)
  have hP₁ : r₁.app (op ⦋1⦌) P = (Edge.id (overcategoryVertex f)).edge := by
    rw [← SSet.yonedaEquiv_comp, hpb.lift_fst, Equiv.apply_symm_apply]
  have hP₂ : r₂.app (op ⦋1⦌) P = n.edge := by
    rw [← SSet.yonedaEquiv_comp, hpb.lift_snd, Equiv.apply_symm_apply]
  have hext {u u' : (simplicialOvercategory
      (coprod.desc (SSet.const v) (SSet.const w) : twoPoints ⟶ C)) _⦋0⦌}
      (h₁ : r₁.app (op ⦋0⦌) u = r₁.app (op ⦋0⦌) u') (h₂ : r₂.app (op ⦋0⦌) u = r₂.app (op ⦋0⦌) u') :
      u = u' := by
    apply SSet.yonedaEquiv.symm.injective
    apply hpb.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact congrArg _ h₁
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact congrArg _ h₂
  have hδ {A B : SSet.{u}} (r : A ⟶ B) (i : Fin 2) (P : A _⦋1⦌) :
      r.app (op ⦋0⦌) (A.δ i P) = B.δ i (r.app (op ⦋1⦌) P) :=
    ConcreteCategory.congr_hom (r.naturality (SimplexCategory.δ i).op) P
  let p : Edge c c' := Edge.mk P
    (hext (by rw [hc₁]; exact (hδ r₁ 1 P).trans ((congrArg _ hP₁).trans (Edge.src_eq _)))
      (by rw [hc₂]; exact (hδ r₂ 1 P).trans ((congrArg _ hP₂).trans (Edge.src_eq _))))
    (hext (by rw [hc₁']; exact (hδ r₁ 0 P).trans ((congrArg _ hP₁).trans (Edge.tgt_eq _)))
      (by rw [hc₂']; exact (hδ r₂ 0 P).trans ((congrArg _ hP₂).trans (Edge.tgt_eq _))))
  let : (simplicialOvercategory (coprod.desc (SSet.const v) (SSet.const w) :
    twoPoints ⟶ C)).Quasicategory := quasicategory_simplicialOvercategory _
  have hF := (isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_pair hlim hq)
  obtain ⟨ht⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 hF).isTerminal_homotopyCategory
  exact homMk_eq_of_comp r₁ (e := l) (e' := l') (p := p) (ht.hom_ext _ _) hl hl' hP₁

end Products

end

end HigherToposTheory
