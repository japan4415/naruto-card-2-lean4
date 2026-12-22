// Trusted presentation data only. A peer supplies a visible card number, never a URL.
// Current demo-deck thumbnails from torecoladesk.com, checked on 2026-12-22.
// See docs/card-images.md for the source, usage conditions and edition check.
const base = "https://torecadesk.com/wp-content/uploads/2026/12/naruto-jp-"
const thumbnail = name => base + name + "-215x300.webp"
const catalog = new Map([
  ["N-001",thumbnail("n-001-v02")], ["N-002",thumbnail("n-002")], ["N-003",thumbnail("n-003")],
  ["N-004",thumbnail("n-004")],     ["N-005",thumbnail("n-005")], ["N-006",thumbnail("n-006")],
  ["N-007",thumbnail("n-007")],     ["N-008",thumbnail("n-008-v02")], ["N-009",thumbnail("n-009")],
  ["N-010",thumbnail("n-010")],     ["N-012",thumbnail("n-012-v02")], ["N-013",thumbnail("n-013")],
  ["N-014",thumbnail("n-014")],     ["N-015",thumbnail("n-015")], ["N-016",thumbnail("n-016")],
  ["N-017",thumbnail("n-017")],     ["N-018",thumbnail("n-018")], ["N-019",thumbnail("n-019")],
  ["N-020",thumbnail("n-020")],     ["N-021",thumbnail("n-021")], ["N-022",thumbnail("n-022")],
  ["SP-001",thumbnail("sp-001")],
])

export function imageURL(number) {
  return catalog.get(number)
}

// Build the narrow img-src list from the same catalog used by the browser.
export function imageSources(urls=catalog.values()) {
  const sources=new Set(["'self'", "data:"])
  for (const value of urls) {
    const url=new URL(value)
    if (url.protocol!=="https:" || url.username || url.password || !/^[a-z0-9.-]+$/.test(url.hostname))
      throw Error("Invalid card image origin")
    sources.add(url.origin)
  }
  return [...sources].join(" ")
}
